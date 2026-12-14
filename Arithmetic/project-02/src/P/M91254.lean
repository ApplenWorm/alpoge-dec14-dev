module
public import P.M06204
public import P.M94007

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w870462.w485000

namespace w460101

variable {K τ : Type} [Field K]

def w809924 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem w229728 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (w809924 y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [w809924, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [w809924, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [w809924, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w593318 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : w809924 y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [w809924, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def w950411 [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((w977728 (Option τ) g).filter fun H => H ≠ 0 ∧ v992012 g H).biUnion fun H => (w809924 y H).roots.toFinset

theorem w033142 [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : w854558 g y a) : a ∈ w950411 y g := by
  classical
  obtain ⟨H, w152520, w954584, w627908⟩ := ha
  unfold w950411
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨w030427 w954584, w152520, w954584⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (w593318 hy w152520), Polynomial.IsRoot, w229728]
  exact w627908

theorem w700116 [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ w950411 y g) : w854558 g y a := by
  classical
  unfold w950411 at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, w152520, w954584⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, w229728] at ha
  exact ⟨H, w152520, w954584, ha.2⟩

theorem w190588 [Fintype τ] (y : τ → K) (g : ℕ) :
    (w950411 y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold w950411
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (w977728 (Option τ) g).filter (fun H => H ≠ 0 ∧ v992012 g H), (w809924 y H).roots.toFinset.card
      ≤ ∑ _H ∈ (w977728 (Option τ) g).filter (fun H => H ≠ 0 ∧ v992012 g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have w954584 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans w954584.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using w591306 (σ := Option τ) (e := g)

end w460101

open w460101 w114374 in
theorem w174761 : w460101 := by
  classical
  intro G G' w513829 hT E g ι _ w hw hgen
  have hG := w513829.1
  have w947525 : v074912.v602443 G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := w950411 E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (w877084 hG g 5)
  have w723505 : G g ≤ G^[5] g := by simpa using w496146 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (w190588 E.y g).trans ((w034647 hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have w794032 : ∀ x ∈ 𝒢, w854558 (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact w968506 (w700116 hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have w789970 := w700116 ha
      exact w968506 (w947525.1 E g a a w789970 w789970).2.2.2.1 w723505
  have w554065 : E.w889322 (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => w968506 (hw.2.2 l) hgm⟩
  obtain ⟨h, w513270, w767044, w167635⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 w554065 hgen ⟨hcard, w794032⟩
  have w816346 : G (G^[5] g) ≤ G' g := by
    have := w967015 w513829 g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, w586498 w513270 w816346, w767044, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, w893298, hzw⟩ := w167635 F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := w033142 E.indep ha
  have w772803 : a ∈ z.A := w893298 a (Finset.mem_union_left _ haS)
  refine ⟨w772803, fun h0 w573381 => ?_⟩
  have w050955 : a⁻¹ ∈ z.A := w893298 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, w772803⟩ * z.φ ⟨a⁻¹, w050955⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, w772803⟩ := by simp [w439130.V.v294081.val, w772803]
  rw [hva] at w573381
  rw [w573381, zero_mul] at hφ
  exact zero_ne_one hφ

end w387988.w430892
