module

public import P.M91773
public import P.M89238
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w083745
open v747052 v747052.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w603152 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).v345744 (fun j => v j i) ≤ v814383 v U :=
  Finset.le_sup (f := fun i => (U i).v345744 fun j => v j i) (Finset.mem_univ i)

theorem v199028 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : v814383 v U ≤ v814383 v V :=
  Finset.sup_mono_fun fun i _ => w766337 _ (h i)

theorem w084317 (v : ρ → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ρ :=
  (Sub.v146988 _ (w972527 U).ge).trans (w458927 _ U)

theorem w337399 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    v814383 v U ≤ V.pow ρ := Finset.sup_le fun i _ => (w766337 _ (h i)).trans (w084317 _ V)

theorem w695713 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : v814383 (Matrix.fromCols v 1) U = v814383 v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (w603152 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (w084317 _ _).trans le_sup_right
  · exact w603152 (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => w603152 (Matrix.fromCols v 1) U (.inr j)
      (w972515.2 ⟨x j, h j ▸ v998217.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem w267162 {R : Type} [CommRing R] (M : w924590.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.tov747052.Sub Unit) {V : κ → M.tov747052.Sub Unit} {B : M.tov747052.Sub ρ}
    (h : ∀ i, (V i).v345744 (fun j => v j i) ≤ B) : M.rel (v814383 v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold v814383
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.w644840 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.w025143 _ _ B)).trans
      (add_le_add ((M.w895721 _ (h i)).trans (M.w112482 _ _ _)) ih)

theorem w320594 {R : Type} [CommRing R] {M : w322504.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    w322504.w553964 (M := M) (v814383 v U) - w322504.w553964 (M := M) (v814383 v V) ≤ ∑ i, (w322504.w553964 (U i) - w322504.w553964 (V i)) := by
  simp only [← w322504.w462199 (h _), ← w322504.w462199 (v199028 v h)]
  rw [← ENNReal.toReal_sum fun i _ => w322504.w306537 _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => w322504.w306537 _ _)
    (w267162 M.tow924590 v U (w603152 v V))

section Closed
variable {T : v556251} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem w057271 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.w857491 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (v556251.w366062 φ (T.w217317 ρ))).2 (T.w473026 ho _)

theorem w332222 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.w282760 S φ ≤ T.w282760 S' φ :=
  ENNReal.toReal_mono (w057271 ho φ) (T.w473026 le _)

theorem w871111 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.v857391 (T.v609327 S) ≤ T.v857391 (T.v609327 S') := by
  refine le_of_tendsto_of_tendsto (v556251.w253585 hS (le.trans ho)).2.2 (v556251.w253585 hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (w332222 ho le φ) hφ

theorem w892834 : T.v857391 (T.v609327 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (v556251.w309285 v556251.w909028 v556251.w891229.1 le_rfl) (v556251.w253585 v556251.w909028 le_rfl).2.1,
    v556251.w891229.2]

theorem w743819 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.w282760 S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.w282760 S 0 = 0 := by
    rw [v556251.w282760, v556251.w033000 v556251.w909028, T.w644840 ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (v556251.w825317 hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem w203746 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.v229830 (U i)) (hV : ∀ i, T.v229830 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.v857391 (T.v609327 (v814383 v U)) - T.v857391 (T.v609327 (v814383 v V)) ≤ ∑ i, (T.v857391 (U i) - T.v857391 (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.v229830 (U i)) → v814383 v U ≤ T.o.pow ρ :=
    fun hU => w337399 v fun i => (hU i).2.1.trans (w972527 _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.v229830 (U i)) →
      Tendsto (fun φ => T.w282760 (v814383 v U) φ / φ) atTop (𝓝 (T.v857391 (T.v609327 (v814383 v U)))) :=
    fun hU => (v556251.w253585 (v556251.w603950 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.v857391 (U i) - T.v857391 (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (w057271 (hU i).2.1 1) (T.w473026 (h i) _)))
  have w247121 : T.rel (v814383 v U) (T.w247121 φ (v814383 v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.v857391 (U i) - T.v857391 (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (w267162 T.tow924590 v U (V := fun i => T.w247121 φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := w972527 T.o ▸ v556251.w909028
      simp only [v556251.w247121, v556251.w943659 φ hC, w972527]
      exact (v747052.Sub.v732127 _ _ _).trans_le (sup_le_sup (w603152 v V i) (w084317 _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).w980270 (hV i) hφ.le
  have w881442 := T.w668624 (v814383 v U) (T.w247121 φ (v814383 v V)) (T.w857491 φ (T.o.pow ρ))
  rw [v556251.w247121, T.w899563] at w881442
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, w057271 (o hV) φ⟩)
    (w881442.trans (add_le_add w247121 le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (w057271 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end w357961.w083745
