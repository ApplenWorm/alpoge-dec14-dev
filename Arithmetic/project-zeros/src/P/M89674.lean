module

public import P.M23067
import P.M16148
import P.M78089
import P.M69452
import P.M99878
import P.M44585
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859.w969117.w745787

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

def w530888 (w : w883580.w178017) (I : Finset v642603) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | v747052.v968609 (w127576 w142571.v818032 w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => v747052.v968609.sup ha hb
  infClosed' := fun _ ha _ hb => v747052.v968609.inf ha hb

theorem w722017 {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : v747052.v968609 𝒰' ι S := by
  induction hS with
  | gen hU => exact v747052.v968609.gen (h hU)
  | bot ι => exact v747052.v968609.bot ι
  | inf _ _ ih₁ ih₂ => exact v747052.v968609.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact v747052.v968609.sup ih₁ ih₂
  | map t _ ih => exact v747052.v968609.map t ih
  | comap t _ ih => exact v747052.v968609.comap t ih

theorem w780904 {I I' : Finset v642603} (h : I ⊆ I') :
    w127576 w142571.v818032 w.A.F I ⊆ w127576 w142571.v818032 w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.v426630 h, hU⟩

theorem w174719 {I I' : Finset v642603} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, v747052.v968609 (w127576 w142571.v818032 w.A.F I) Unit (y.step a))
    (hz : ∀ a, v747052.v968609 (w127576 w142571.v818032 w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).v008408 = (∫ t, Real.exp (s * t) ∂y.v008408) * ∫ t, Real.exp (s * t) ∂z.v008408 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have h2 := w322504.Indep.w693026 (w313321.v255836 w.A.prod hd) (v747052.w192405 _) (v747052.w192405 _) hm
    hy hz hy hz
  have := w560912.w904440 hm y y
  have := w560912.w904440 hm z z
  have w451795 : (y ⊞₂ z).v008408 = ((w560912.w663959 y y).prod (w560912.w663959 z z)).map fun p => p.1.1 + p.2.1 := by
    rw [w560912.v008408, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have w527694 := integral_prod_mul (μ := w560912.w663959 y y) (ν := w560912.w663959 z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at w527694
  rw [w451795, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [w527694]
  simp only [w560912.v008408]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem w132473 {N : ℕ} {J : Fin N → Finset v642603} (w513829 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.w152852 (u i))
    (hw : ∀ i a, v747052.v968609 (w127576 w142571.v818032 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, v747052.v968609 (w127576 w142571.v818032 w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.w152852 ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).v008408 =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).v008408).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, v746865.w152852.v665726, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, w560912.w767154]
      split_ifs
      · have h0 : (v747052.Sub.v663963 (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          v747052.Sub.v306500 _
        exact h0 ▸ v747052.v968609.comap (0 : Matrix Unit Unit ℚ) (v747052.v968609.bot Unit)
      · exact v747052.v968609.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [w560912.v008408, w560912.w503308 (w280452 w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact w513829 (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, v746865.w152852.box (hu a) ih2, ?_⟩
    · exact (w560912.w357627 (fun _ => (0 : ℝ)) (w530888 w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => w722017 (w780904 Finset.subset_union_left) (hw a c))
        (fun c => w722017 (w780904 Finset.subset_union_right) (ih1 c))).2 b
    · rw [w174719 hd (hw a) ih1 s, ih3]

end w920300.w400859.w969117.w745787
