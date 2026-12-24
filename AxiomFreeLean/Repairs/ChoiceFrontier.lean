import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Set.NAry

/-!
# Zero-axiom proofs for some choice-frontier candidates

Each theorem here has exactly the statement of a theorem of Lean core or mathlib that appears in
the `choice_free` part of `results/CounterfactualGain.tsv`, written as `type_of%` so that the two
statements cannot drift apart. The original has class 7 and the one here has class 0.
`Audit/ChoiceFrontier.lean` checks both facts and prints where choice enters the original proof.
-/

namespace AxiomFreeLean.Repairs

/-- Replaces `Set.forall_mem_image2`, whose proof is `by grind`. -/
theorem zero_set_forall_mem_image2 : type_of% @Set.forall_mem_image2 := by
  intros
  exact ⟨fun h x hx y hy => h _ ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, e⟩ => e ▸ h x hx y hy⟩

/-- Replaces `Set.image2_subset_iff`, which uses `Set.forall_mem_image2`. -/
theorem zero_set_image2_subset_iff : type_of% @Set.image2_subset_iff := by
  intros
  exact ⟨fun h x hx y hy => h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, e⟩ => e ▸ h x hx y hy⟩

/-- Replaces `Set.image_mono`, whose proof is `by grind`. -/
theorem zero_set_image_mono : type_of% @Set.image_mono := by
  intro _ _ f s t h
  exact fun _ ⟨x, hx, e⟩ => ⟨x, h hx, e⟩

/-- Replaces `Function.Injective.mem_set_image`, which closes one direction with `grind`. -/
theorem zero_injective_mem_set_image : type_of% @Function.Injective.mem_set_image := by
  intro _ _ f hf s a
  exact ⟨fun ⟨_, hx, e⟩ => hf e ▸ hx, fun h => ⟨a, h, rfl⟩⟩

/-- Replaces `Int.natCast_eq_zero`, whose proof is `by omega`. -/
theorem zero_int_natCast_eq_zero : type_of% @Int.natCast_eq_zero := by
  intros
  exact ⟨fun h => Int.ofNat.inj h, fun h => congrArg Int.ofNat h⟩

/-- Replaces `Int.natCast_dvd_natCast`, which uses `Int.natCast_eq_zero` through `simp`. -/
theorem zero_int_natCast_dvd_natCast : type_of% @Int.natCast_dvd_natCast := by
  intro m n
  refine ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ⟨Int.ofNat c, congrArg Int.ofNat h⟩⟩
  cases c with
  | ofNat k => exact ⟨k, Int.ofNat.inj h⟩
  | negSucc k =>
    refine ⟨k + 1, ?_⟩
    have h' : Int.ofNat n = Int.negOfNat (m * (k + 1)) := h
    generalize m * (k + 1) = j at h' ⊢
    cases j with
    | zero => exact Int.ofNat.inj h'
    | succ j => exact Int.noConfusion h'

/-- Replaces `List.eq_nil_iff_forall_not_mem`, where `simp` uses `Classical.not_forall` and
`Classical.not_not`. -/
theorem zero_list_eq_nil_iff_forall_not_mem : type_of% @List.eq_nil_iff_forall_not_mem := by
  intro _ l
  constructor
  · intro h a ha
    subst h
    exact nomatch ha
  · intro h
    cases l with
    | nil => rfl
    | cons a t => exact (h a (.head t)).elim

/-- Replaces `monotone_nat_of_le_succ`. The original goes through `LE.le.eq_or_lt`, stated for every
partial order. At that generality it is excluded middle (see `Principles.ltOrEqOfLe_iff`), but on
`Nat` induction is enough. -/
theorem zero_monotone_nat_of_le_succ : type_of% @monotone_nat_of_le_succ := by
  intro _ _ f h a b hab
  induction hab with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (h _)

end AxiomFreeLean.Repairs
