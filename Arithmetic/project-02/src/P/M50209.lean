module

public import P.M17319
public import P.M25686

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.w560388.w779380
open w357961.w080701

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

namespace w207321
variable (X : w207321 p Ω j κ) {E : Set (v080436 B)}

theorem w217454 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.w789414.2.1 E E hE hE, Set.inter_self]

theorem w757672 (hE : MeasurableSet E) : v825352 (X.e E) = X.C.cell E := X.w789414.2.2.2.1 E hE

theorem w003749 (hE : MeasurableSet E) : v825352 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.w789414.1, ← Set.union_compl_self E, X.w789414.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.w757672 hE.compl]

theorem w509695 (hE : MeasurableSet E) {φ : v879065 Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  w839227 (X.w217454 hE) (X.w757672 hE ▸ h) (X.w003749 hE ▸ h')

theorem w810375 (hE : MeasurableSet E) : X.e E = w571012 X.C (E.indicator 1) := by
  have w218043 : ∀ F : Set (v080436 B), MeasurableSet F → v825352 (w571012 X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [w999259 (.v371112 hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - w571012 X.C (E.indicator 1) = w571012 X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← w086005 (.v371112 hE.compl) (.v371112 hE), Set.indicator_compl_add_self, w165171]
  refine v747052.w311867 (X.w217454 hE) ?_ ((X.w757672 hE).trans (w218043 E hE).symm) ?_
  · rw [← w409202 (.v371112 hE) (.v371112 hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.w003749 hE).trans (w218043 _ hE.compl).symm

theorem w148017 {σ : Type} {F : σ → Set (v080436 B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.w789414.1
  | cons β l ih =>
    have w766448 : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.w789414.2.1 _ _ (hF β) w766448]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem w154790 (β : B) : w509382 X.C fun ω => (ω β).1 where
  w766448 := by fun_prop
  mem := by
    rw [X.law, w733344]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem w001824 {N : B → w816164 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (w807418 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).w807418.step a) (D : ℕ) (k : B → ℤ) :
    X.e (w441847 (p := p) D k) = w836132 fun β => (N β).v780494 p D (k β) := by
  have line : ∀ i, MeasurableSet {a | w037675 p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have w766448 : ∀ β, MeasurableSet {ω : v080436 B | w037675 p D (ω β).1 = k β} := fun β => (X.w154790 β).w766448 (line _)
  have one : ∀ β, (N β).v780494 p D (k β) = X.e {ω | w037675 p D (ω β).1 = k β} := fun β => by
    rw [← w631184 (X.w154790 β) (up β) (w807418 β), w816164.v780494, w668163 _ (.v371112 (line _)), X.w810375 (w766448 β)]
    rfl
  simp only [one]
  rw [w836132, ← X.w148017 w766448]
  exact congrArg _ (Set.ext fun ω => by simp [w441847, w037675])
end w207321

end w357961.w560388.w779380
