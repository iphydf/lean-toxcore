import RulesTest.Shout

def main : IO UInt32 := do
  let shouted := RulesTest.shout "lean"
  IO.println shouted
  return if shouted == "HELLO, LEAN" then 0 else 1
