import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section w597018

variable {k E : Type} [Field k] [Field E] [Algebra k E] [w030724 k E]

private theorem w255836 {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem w613788 (hC : w325526) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : w877358 k E, P.v121985 t = 1 ∧ ∀ Q : w877358 k E, 0 < Q.v121985 t → Q = P := by
  have w846707 : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, w795580⟩ := hC.w438562 k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at w795580
  obtain ⟨P, hP, hQ⟩ := w255836 _ w795580
  have w107972 : ∀ Q : w877358 k E, w902588.v964276 k t⁻¹ Q = -Q.v121985 t := fun Q => by
    rw [w439130.w902588.v432712 hC.w907986 (inv_ne_zero w846707), Q.w926864 hC.w633397 w846707]
  refine ⟨P, ?_, fun Q w307765 => ?_⟩
  · rw [w107972, neg_neg] at hP
    omega
  · by_contra w713276
    have := hQ Q w713276
    rw [w107972, neg_neg] at this
    omega

private theorem w242430 (hC : w325526) (P : w877358 k E) {y : E} (hy : y ≠ 0) :
    0 < P.v121985 y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.w130204 k E P, hC.w130204 k E P, P.w428718 hy, P.w428718 (inv_ne_zero hy),
    P.w926864 hC.w633397 hy]
  omega

omit [w030724 k E] in
private theorem w153165 (P : w877358 k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.w329091 a) (pow_mem hg n)

private theorem w259559 (hC : w325526) (P : w877358 k E) {g : E} {c : k}
    (hg : P.v121985 (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.v121985 (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have w800943 : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, w877358.v511322] at hg
    exact zero_ne_one hg
  have w000881 : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have w939040 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.w130204 k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.w329091 c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have w372025 : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [w372025, h, mul_zero]
  have w078597 : P.v121985 (aeval g s) = 0 := by
    have hy : P.v494659 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.w058150 hC.w633397 (Or.inr hg.ge : P.v494659 1 (g - algebraMap k E c))
        ((hC.w130204 k E P _).1 (w153165 P w939040 u))
      simpa using this
    have h0 : P.v494659 0 (aeval g s) := by
      rw [hsplit]
      exact hC.w252861 k E P 0 _ _ (P.w133803 hC.w041664 _) (P.w826404 (by norm_num) hy)
    rw [P.w428718 hs0] at h0
    by_contra w713276
    have h1 : P.v494659 1 (aeval g s) := (P.w428718 hs0).2 (by omega)
    have h2 := P.w305260 hC.w633397 hC.w252861 h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact w000881 (P.w493646 hC.w041664 h2)
  rw [w372025, hC.w633397 k E P _ _ (pow_ne_zero _ w800943) hs0, P.v182947 hC.w633397 w800943, hg, w078597]
  ring

private theorem w702346 (hC : w325526) {f : E} (c : k) (x : w877358 k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.v494659 0 f ∧ x.val f = c) ↔ 0 < x.v121985 (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.w086193 hC.w701526 h0
    rw [x.w428718 hfc] at this
    omega
  · intro h
    have h1 : x.v494659 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h1⟩
    have := hC.w252861 k E x 0 _ _ (x.w826404 (by norm_num) h1) (x.w133803 hC.w041664 c)
    simpa using this

omit [w030724 k E] in
private theorem w835391 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have w573381 : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, w573381] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end w597018

theorem w452064 : w221010 := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have w592256 : Transcendental k f := w904007 hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.w603287 k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with w697879
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have w428092 : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have w372025 : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    w592256 ⟨r, hr, by rw [← w428092, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with w204067
  have w595136 : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, w428092, w428092]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero w595136 (w372025 q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with w467053
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [w467053, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have w846707 : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have w132991 : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← w835391 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, w467053, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, w577635⟩ := w613788 hC w132991 hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 w846707
  have w500537 : ∀ x : w877358 k F, (x.v494659 0 f ∧ x.val f = c) ↔ x.v746011 k⟮f⟯ = P := by
    intro x
    rw [w702346 hC c x hfc, w242430 hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.v746011 k⟮f⟯).v121985 t ↔ x.v746011 k⟮f⟯ = P :=
      ⟨w577635 _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, w242430 hC _ w846707]
    exact Iff.rfl
  obtain ⟨S, hS, w790653⟩ := hC.w189089 k k⟮f⟯ F P a ha
  have hsum :=
    w171112 (fun x : w877358 k F => x.v494659 0 f ∧ x.val f = c) (fun x => x.v121985 a) S
      (fun x hx _ => (hS x).1 ((w500537 x).1 hx))
  have w107372 : ∑ x ∈ S with (x.v494659 0 f ∧ x.val f = c), x.v121985 a = ∑ Q ∈ S, Q.v121985 a :=
    Finset.sum_filter_of_ne fun x hx _ => (w500537 x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.v121985 a).trans ?_
  · convert w107372 using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← w790653, ← w204067]
  have w462405 : P.v121985 (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.w633397 k k⟮f⟯ P N (aeval g q) w595136 (w372025 q hq)
  rw [hK, w259559 hC P w462405 (w372025 p hp), w259559 hC P w462405 (w372025 q hq)] at h1
  omega

end w439130.w902588.w984841
