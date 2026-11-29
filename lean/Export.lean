/-
Writes the module files of the chain (`Modules.lean`) to `../export/mod`.

  LEAN_PATH=. lean Export.lean
-/
import Modules

#port_modules "../export/mod"
