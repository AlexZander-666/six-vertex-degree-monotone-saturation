import LeanChecker

/-! Use the toolchain's own kernel replay routine, serially and only for these modules.
This verification driver is not imported by the theorem. -/
#eval do
  let mods := (← IO.FS.readFile "modules.txt").splitOn "\n" |>.filter (· != "")
  for s in mods do
    unless s == "Sat54" || s.startsWith "Sat54." do
      throw (IO.userError s!"unexpected module {s}")
    replayFromImports s.toName
    IO.println s!"REPLAY OK {s}"
