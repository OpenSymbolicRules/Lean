module

public import OSR.IntegrationFindings

@[expose] public section

/-! Shared source information for the strengthened RUBI variants. -/

namespace OSR.IntegrationNum1.Helpers

open OSR OSR.Calculus OSR.IntegrationFindings

def repo : String := "OpenSymbolicRules/Integration"
def rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := repo, locator := legacy, revision := some rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end OSR.IntegrationNum1.Helpers
