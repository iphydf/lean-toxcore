/-!
Write a private file so that we never lose the old one. After a crash or a power cut, the file has
either the old or the new contents.
-/

namespace Tox.Io

@[extern "tox_sync_file"]
private opaque syncFile (path : @& String) : IO Unit

/-- Write a file. This fails if the disk is full. `IO.FS.writeBinFile` doesn't, because it only
notices that when it closes the file. -/
def writeAll (path : System.FilePath) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile path .write fun file => do
    file.write bytes
    file.flush

/-- Replace the contents of a file. Only the owner can read the new file, also while we write it. -/
def replaceFile (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let fresh := path.addExtension "new"
  IO.FS.writeBinFile fresh .empty
  IO.setAccessRights fresh { user := { read := true, write := true } }
  writeAll fresh bytes
  syncFile fresh.toString
  IO.FS.rename fresh path
  -- The new name is only safe once the directory is on the disk too. The data is fine without it.
  let dir := match path.parent with
    | some dir => if dir.toString.isEmpty then "." else dir.toString
    | none => "."
  try syncFile dir catch _ => pure ()

end Tox.Io
