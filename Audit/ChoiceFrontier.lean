import AxiomFreeLean.Principles
import AxiomFreeLean.Repairs.ChoiceFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Constants used directly by the proof of `name` that themselves depend on `Classical.choice`. -/
private def choiceSources (name : Name) : CommandElabM (List Name) := do
  let env := (← getEnv).setExporting false
  let some value := (env.find? name).bind (·.value? (allowOpaque := true)) | return []
  let mut found := []
  for used in value.getUsedConstants do
    if (← liftCoreM <| collectAxioms used).contains ``Classical.choice then
      found := used :: found
  return found.mergeSort fun a b => a.toString ≤ b.toString

/-- Check that the original has class 7, and that its replacement has the same statement and
class 0. Print where choice enters the original's proof. -/
private def compareRepair (original replacement : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some a := env.find? original | throwError "missing {original}"
  let some b := env.find? replacement | throwError "missing {replacement}"
  let levels := a.levelParams.map mkLevelParam
  unless a.levelParams.length == b.levelParams.length &&
      b.type.instantiateLevelParams b.levelParams levels == a.type do
    throwError "{replacement} does not have the statement of {original}"
  let originalAxioms ← liftCoreM <| collectAxioms original
  unless originalAxioms.size == 3 &&
      [``propext, ``Quot.sound, ``Classical.choice].all originalAxioms.contains do
    throwError "{original} does not have class 7: {originalAxioms}"
  let axioms ← liftCoreM <| collectAxioms replacement
  unless axioms.isEmpty do throwError "{replacement} depends on {axioms}"
  IO.println s!"{original}: class 7, choice enters through {← choiceSources original}"
  IO.println s!"  {replacement}: identical statement, class 0"

run_cmd do
  compareRepair ``Set.forall_mem_image2 ``AxiomFreeLean.Repairs.zero_set_forall_mem_image2
  compareRepair ``Set.image2_subset_iff ``AxiomFreeLean.Repairs.zero_set_image2_subset_iff
  compareRepair ``Set.image_mono ``AxiomFreeLean.Repairs.zero_set_image_mono
  compareRepair ``Function.Injective.mem_set_image
    ``AxiomFreeLean.Repairs.zero_injective_mem_set_image
  compareRepair ``Int.natCast_eq_zero ``AxiomFreeLean.Repairs.zero_int_natCast_eq_zero
  compareRepair ``Int.natCast_dvd_natCast ``AxiomFreeLean.Repairs.zero_int_natCast_dvd_natCast
  compareRepair ``List.eq_nil_iff_forall_not_mem
    ``AxiomFreeLean.Repairs.zero_list_eq_nil_iff_forall_not_mem
  compareRepair ``monotone_nat_of_le_succ ``AxiomFreeLean.Repairs.zero_monotone_nat_of_le_succ

#print axioms AxiomFreeLean.Principles.ltOrEqOfLe_iff
#print axioms AxiomFreeLean.Principles.eqOrNe_iff
#print axioms AxiomFreeLean.Principles.byContra_iff
#print axioms AxiomFreeLean.Principles.notForall_iff
#print axioms AxiomFreeLean.Principles.orIffNotImpLeft_iff
#print axioms AxiomFreeLean.Principles.notIffNot_iff
#print axioms AxiomFreeLean.Principles.emptyOrNonempty_iff
#print axioms AxiomFreeLean.Principles.andForallNe_iff
#print axioms AxiomFreeLean.Principles.trich_iff
#print axioms AxiomFreeLean.Principles.notAndOr_iff
