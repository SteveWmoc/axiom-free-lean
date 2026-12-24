import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Set.Basic

/-!
# Choice-frontier candidates that are classical principles

Each proposition below is the statement of a theorem of Lean core or mathlib that appears in the
`choice_free` part of `results/CounterfactualGain.tsv` (at `Type`, or `Sort 1`, when the original is
universe polymorphic). Each is proved equivalent to excluded middle, and the last one to weak excluded
middle, without `Classical.choice`. So none of them has a choice-free proof at its stated
generality unless that principle has one.

Some of the equivalences use `propext` or `Quot.sound`. `Audit/ChoiceFrontier.lean` prints which.
-/

namespace AxiomFreeLean.Principles

/-- Excluded middle. -/
def LEM : Prop := ∀ p : Prop, p ∨ ¬p

/-- Weak excluded middle. -/
def WLEM : Prop := ∀ p : Prop, ¬p ∨ ¬¬p

theorem lem_of_dne (h : ∀ p : Prop, ¬¬p → p) : LEM :=
  fun _ => h _ fun n => n (.inr fun hp => n (.inl hp))

def LtOrEqOfLe : Prop := ∀ {α : Type} [PartialOrder α] {a b : α}, a ≤ b → a < b ∨ a = b

theorem ltOrEqOfLe_iff : LtOrEqOfLe ↔ LEM :=
  ⟨fun h p => match h (α := Prop) (a := p) (b := True) (fun _ => trivial) with
    | .inl l => .inr fun hp => (lt_iff_le_not_ge.1 l).2 fun _ => hp
    | .inr e => .inl (of_eq_true e),
   fun em _ _ a b hab => match em (b ≤ a) with
    | .inl hba => .inr (le_antisymm hab hba)
    | .inr n => .inl (lt_iff_le_not_ge.2 ⟨hab, n⟩)⟩

def EqOrNe : Prop := ∀ {α : Type} (x y : α), x = y ∨ x ≠ y

theorem eqOrNe_iff : EqOrNe ↔ LEM :=
  ⟨fun h p => match h p True with
    | .inl e => .inl (of_eq_true e)
    | .inr n => .inr fun hp => n (eq_true hp), fun em _ x y => em (x = y)⟩

def ByContra : Prop := ∀ {p : Prop}, (¬p → False) → p

theorem byContra_iff : ByContra ↔ LEM :=
  ⟨fun h => lem_of_dne fun _ => h, fun em p n => (em p).elim id fun k => (n k).elim⟩

def NotForall : Prop := ∀ {α : Type} {p : α → Prop}, (¬∀ x, p x) ↔ ∃ x, ¬p x

theorem notForall_iff : NotForall ↔ LEM :=
  ⟨fun h => lem_of_dne fun p n =>
    let ⟨x, _⟩ := (h (α := PLift p) (p := fun _ => False)).1 fun k => n fun hp => k ⟨hp⟩
    x.down,
   fun em _ p => ⟨fun n => (em (∃ x, ¬p x)).elim id fun k =>
      (n fun x => (em (p x)).elim id fun kx => (k ⟨x, kx⟩).elim).elim,
    fun ⟨x, hx⟩ h => hx (h x)⟩⟩

def OrIffNotImpLeft : Prop := ∀ {a b : Prop}, a ∨ b ↔ (¬a → b)

theorem orIffNotImpLeft_iff : OrIffNotImpLeft ↔ LEM :=
  ⟨fun h _ => h.2 id, fun em a _ => ⟨fun o n => o.elim (fun x => (n x).elim) id,
    fun f => (em a).elim .inl fun n => .inr (f n)⟩⟩

def NotIffNot : Prop := ∀ {a b : Prop}, (¬a ↔ ¬b) ↔ (a ↔ b)

theorem notIffNot_iff : NotIffNot ↔ LEM :=
  ⟨fun h => lem_of_dne fun _ => (h.1 ⟨fun n k => n (fun m => m k), fun n k => k n⟩).1,
   fun em a b => ⟨fun h => ⟨fun x => (em b).elim id fun n => (h.2 n x).elim,
      fun x => (em a).elim id fun n => (h.1 n x).elim⟩, fun h => not_congr h⟩⟩

def EmptyOrNonempty : Prop := ∀ {α : Type} (s : Set α), s = ∅ ∨ s.Nonempty

theorem emptyOrNonempty_iff : EmptyOrNonempty ↔ LEM :=
  ⟨fun h p => match h (α := Unit) {_x | p} with
    | .inl e => .inr fun hp => (show () ∈ (∅ : Set Unit) from e ▸ hp)
    | .inr ⟨_, hp⟩ => .inl hp,
   fun em _ s => (em s.Nonempty).elim .inr fun n =>
      .inl (funext fun x => propext ⟨fun h => n ⟨x, h⟩, False.elim⟩)⟩

def AndForallNe : Prop := ∀ {α : Type} {p : α → Prop} (a : α),
  (p a ∧ ∀ b, b ≠ a → p b) ↔ ∀ b, p b

theorem andForallNe_iff : AndForallNe ↔ LEM :=
  ⟨fun h => (h (α := Prop) (p := fun q => q ∨ ¬q) True).1
      ⟨.inl trivial, fun _ n => .inr fun hq => n (eq_true hq)⟩,
   fun em _ _ a => ⟨fun ⟨x, y⟩ b => (em (b = a)).elim (fun e => e ▸ x) (y b),
     fun h => ⟨h a, fun b _ => h b⟩⟩⟩

def Trich : Prop := ∀ {α : Type} (r : α → α → Prop) [Std.Trichotomous r] (a b : α),
  r a b ∨ a = b ∨ r b a

theorem trich_iff : Trich ↔ LEM :=
  ⟨fun h p =>
    let r : Bool → Bool → Prop := fun x y => match x, y with
      | false, true => p | true, false => ¬p | _, _ => False
    haveI : Std.Trichotomous r := ⟨fun a b => match a, b with
      | false, false => fun _ _ => rfl | true, true => fun _ _ => rfl
      | false, true => fun n k => (k n).elim | true, false => fun k n => (k n).elim⟩
    match h r false true with
    | .inl hp => .inl hp | .inr (.inl e) => Bool.noConfusion e | .inr (.inr n) => .inr n,
   fun em _ r _ a b => (em (r a b)).elim .inl fun x => .inr ((em (r b a)).elim .inr fun y =>
      .inl (Std.Trichotomous.trichotomous a b x y))⟩
/-! ### Weak excluded middle, not the full principle -/


def NotAndOr : Prop := ∀ {a b : Prop}, ¬(a ∧ b) ↔ ¬a ∨ ¬b

theorem notAndOr_iff : NotAndOr ↔ WLEM :=
  ⟨fun h _ => h.1 fun ⟨x, n⟩ => n x,
   fun w a _ => ⟨fun n => (w a).elim .inl fun k => .inr fun y => k fun x => n ⟨x, y⟩,
    fun o ⟨x, y⟩ => o.elim (· x) (· y)⟩⟩

/-! ### Each proposition is the original theorem's statement -/

example : LtOrEqOfLe := @lt_or_eq_of_le.{0}
example : LtOrEqOfLe := @LE.le.lt_or_eq.{0}
example : EqOrNe := @eq_or_ne.{1}
example : ByContra := @Classical.byContradiction
example : ByContra := @by_contra
example : NotForall := @Classical.not_forall.{1}
example : OrIffNotImpLeft := @Classical.or_iff_not_imp_left
example : NotIffNot := @not_iff_not
example : EmptyOrNonempty := @Set.eq_empty_or_nonempty.{0}
example : AndForallNe := @and_forall_ne.{1}
example : Trich := fun r _ a b => trichotomous.{1} (r := r) a b
example : NotAndOr := @not_and_or

end AxiomFreeLean.Principles
