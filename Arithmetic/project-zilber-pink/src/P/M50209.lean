module

public import P.M17319
public import P.M25686

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.w560388.w779380
open w357961.w080701

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

namespace w207321
variable (X : w207321 p Ω j κ) {E : Set (v080436 B)}

theorem w217454 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.w789414.2.1 E E hE hE, Set.inter_self]

theorem w757672 (hE : MeasurableSet E) : v825352 (X.e E) = X.C.cell E := X.w789414.2.2.2.1 E hE

private theorem w147415 (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.w789414.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.w789414.1]

theorem w003749 (hE : MeasurableSet E) : v825352 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.w147415 hE, X.w757672 hE.compl]

theorem w509695 (hE : MeasurableSet E) {φ : v879065 Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  w839227 (X.w217454 hE) (by rwa [X.w757672 hE]) (by rwa [X.w003749 hE])

theorem w810375 (hE : MeasurableSet E) : X.e E = w571012 X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → v825352 (w571012 X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (w999259 (.v371112 hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine v747052.w311867 (X.w217454 hE) ?_ ((X.w757672 hE).trans (im E hE).symm) ?_
  · rw [← w409202 (.v371112 hE) (.v371112 hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : w571012 X.C (E.indicator 1) + w571012 X.C (Eᶜ.indicator 1) = 1 := by
      rw [← w086005 (.v371112 hE) (.v371112 hE.compl), Set.indicator_self_add_compl, w165171]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.w003749 hE).trans (im _ hE.compl).symm

theorem w148017 {σ : Type} {F : σ → Set (v080436 B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.w789414.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.w789414.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem w154790 (β : B) : w509382 X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem w001824 {N : B → w816164 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (w807418 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).w807418.step a) (D : ℕ) (k : B → ℤ) :
    X.e (w441847 (p := p) D k) = w836132 fun β => (N β).v780494 p D (k β) := by
  have hf : Measurable (w037675 p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : v080436 B | w037675 p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).v780494 p D (k β) = X.e {ω | w037675 p D (ω β).1 = k β} := fun β => by
    rw [← w631184 (X.w154790 β) (up β) (w807418 β), w816164.v780494,
      w668163 _ (.v371112 (measurableSet_eq_fun hf measurable_const)), X.w810375 (hF β)]
    rfl
  simp only [w836132, pr, ← X.w148017 hF]
  congr 1
  ext
  simp [w441847, w037675]
end w207321

end w357961.w560388.w779380
