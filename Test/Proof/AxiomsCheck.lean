import Lean
import Proof.Codec
import Proof.Handshake
import Proof.SodiumLaws

/-!
Verify that every constant in `Proof.*` modules (outside `Proof.SodiumLaws`),
including private and out-of-namespace declarations, depends only on the three
standard Lean axioms, and that `Proof.Handshake` and `Proof.Codec` never
transitively import `Tox.Crypto.Sodium` or `Proof.SodiumLaws`. Also verify that
`Proof.SodiumLaws` depends only on the standard axioms plus its eleven stated
libsodium axioms.
-/

open Lean

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def sodiumAxioms : List Name :=
  [ ``Proof.SodiumLaws.seal_size
  , ``Proof.SodiumLaws.open_seal
  , ``Proof.SodiumLaws.aeadSeal_size
  , ``Proof.SodiumLaws.aeadOpen_seal
  , ``Proof.SodiumLaws.xchachaSeal_size
  , ``Proof.SodiumLaws.xchachaOpen_seal
  , ``Proof.SodiumLaws.shared_comm
  , ``Proof.SodiumLaws.x25519_comm
  , ``Proof.SodiumLaws.verify_sign
  , ``Proof.SodiumLaws.signBoxPublic_signPublic
  , ``Proof.SodiumLaws.macVerify_mac ]

/-- Check every constant in the selected imported modules with
`Lean.collectAxioms`. Running this from `#eval` uses the cached axiom extension
loaded by `import` (the same cache as `#print axioms`) without `unsafe`. -/
private def checkAxioms (label : Name) (allowed : List Name)
    (select : Name → Bool) : CoreM Unit := do
  let env ← getEnv
  let imported := env.header.moduleNames
  let mut count := 0
  let mut bad : Array (Name × Array Name) := #[]
  for h : i in [:imported.size] do
    if select imported[i] then
      if let some data := env.header.moduleData[i]? then
        for name in data.constNames do
          count := count + 1
          let axs ← collectAxioms name
          let extra := axs.filter fun a => !allowed.contains a
          if !extra.isEmpty then
            bad := bad.push (name, extra)
  if count == 0 then
    throwError "{label}: found 0 matching constants"
  if !bad.isEmpty then
    let lines := bad.map fun (name, extra) =>
      s!"  {name} uses disallowed axioms {extra}"
    let detail := String.intercalate "\n" lines.toList
    throwError "{label}: {bad.size} constant(s) use disallowed axioms:\n{detail}"
  IO.println s!"{label}: checked {count} constants"

#eval show CoreM Unit from do
  checkAxioms `Proof.Handshake standardAxioms fun m =>
    (`Proof).isPrefixOf m && !(`Proof.SodiumLaws).isPrefixOf m
  checkAxioms `Proof.Codec standardAxioms (· == `Proof.Codec)
  checkAxioms `Proof.SodiumLaws (standardAxioms ++ sodiumAxioms)
    (`Proof.SodiumLaws).isPrefixOf

/-- Import `modName` alone and check its transitive imports, including private
ones, without loading environment extensions. -/
private def checkForbiddenImports (modName : Name) (forbidden : List Name) : IO Unit := do
  let env ← importModules #[{ module := modName }] {} (level := .private)
  let imported := env.header.moduleNames
  for badMod in forbidden do
    if imported.contains badMod then
      throw (IO.userError s!"{modName}: transitively imports forbidden module {badMod}")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  checkForbiddenImports `Proof.Handshake [`Tox.Crypto.Sodium, `Proof.SodiumLaws]
  checkForbiddenImports `Proof.Codec [`Tox.Crypto.Sodium, `Proof.SodiumLaws]

-- Confirm the concrete ByteArray contact-request theorem instantiates with the
-- axiomatised libsodium LawfulPrimitives instance.
section SodiumInstantiation
open scoped Tox.Crypto.Sodium

example :=
  @Proof.contactRequest_opens_as_handshake_bytes Tox.Crypto.Sodium.Secret
    inferInstance inferInstance

end SodiumInstantiation
