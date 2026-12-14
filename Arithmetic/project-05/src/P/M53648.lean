module
public import P.M35996
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

noncomputable section
namespace w387988.w430892
open w439130.V.w618655 Module Polynomial NumberField

namespace w907975

theorem w125495 {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  set w := InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := InfinitePlace.apply φ x
  rw [NumberField.mulHeight₁_eq, ← hw]
  have h₁ : 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := one_le_finprod fun v => le_max_right _ _
  have h₂ : 1 ≤ ∏ v ∈ Finset.univ.erase w, max (v x) 1 ^ v.mult :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun v _ => one_le_pow₀ (le_max_right _ _)
  have h₃ : w x ≤ max (w x) 1 ^ w.mult :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) w.mult_ne_zero)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
  have h₄ : 0 ≤ max (w x) 1 ^ w.mult := pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _
  calc w x ≤ max (w x) 1 ^ w.mult := h₃
    _ ≤ (∏ v ∈ Finset.univ.erase w, max (v x) 1 ^ v.mult) * max (w x) 1 ^ w.mult := le_mul_of_one_le_left h₄ h₂
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁

def w569115 {D : ℕ} (c : Fin (D + 1) → ℤ) : ℤ[X] := ∑ i : Fin (D + 1), monomial (i : ℕ) (c i)

theorem w304486 {D : ℕ} (c : Fin (D + 1) → ℤ) : (w569115 c).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

def w560409 (D B : ℕ) : ℕ := (B * B + 1) ^ D * 2 ^ D

theorem v708517 {Γ : ℕ → ℕ} (hΓ : w767388 Γ) (D B : ℕ) :
    B * (2 * w560409 D B + 1) ^ (D + 1) * D ≤ Γ^[9] (D + B) := by
  set b := D + B
  have hB : B ≤ Γ^[0] b := by simp [b]
  have hD : D ≤ Γ^[0] b := by simp [b]
  have h₁ : (b + 2) ^ 2 ≤ Γ^[1] b := hΓ.w738684 (i := 0) (by simp) (by simp)
  have w287275 : B ≤ b := by omega
  have h₂ : B * B + 1 ≤ Γ^[1] b := le_trans (by nlinarith) h₁
  have h₃ : (B * B + 1) ^ D ≤ Γ^[2] b := hΓ.v049081 h₂ (hΓ.up hD (by norm_num))
  have h₄ : 2 ^ D ≤ Γ^[2] b := hΓ.up (hΓ.w089393 hD) (by norm_num)
  have h₅ : w560409 D B ≤ Γ^[3] b := hΓ.v904578 h₃ h₄
  have h₆ : (w560409 D B + 2) ^ 2 ≤ Γ^[4] b := hΓ.w738684 (by omega) (by have := hΓ.w016201 3 b; omega)
  have h₇ : 2 * w560409 D B + 1 ≤ Γ^[4] b := le_trans (by nlinarith) h₆
  have h₈ : D + 1 ≤ Γ^[4] b := hΓ.up (le_trans (by omega) (hΓ.w877084 1 b)) (by norm_num)
  have h₉ : (2 * w560409 D B + 1) ^ (D + 1) ≤ Γ^[5] b := hΓ.v049081 h₇ h₈
  have h₁₀ : B * (2 * w560409 D B + 1) ^ (D + 1) ≤ Γ^[6] b := hΓ.v904578 (hΓ.up hB (by norm_num)) h₉
  exact hΓ.up (hΓ.v904578 h₁₀ (hΓ.up hD (by norm_num))) (by norm_num)

end w907975

open w907975 in
theorem w553556 {Γ : ℕ → ℕ} (hΓ : w767388 Γ) (E : Type) [Field E] [CharZero E] (D B : ℕ) :
    ∃ S : Finset E, S.card ≤ Γ^[9] (D + B) ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra K E] (x : K),
      finrank ℚ K ≤ D → Height.mulHeight₁ x ≤ B → algebraMap K E x ∈ S := by
  classical
  set C := w560409 D B
  let T : Finset (ℕ × (Fin (D + 1) → ℤ)) :=
    Finset.Icc 1 B ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(C : ℤ)) C
  let roots' : ℕ × (Fin (D + 1) → ℤ) → Finset E := fun p =>
    (((w569115 p.2).map (Int.castRingHom E)).roots.toFinset).image (· / (p.1 : E))
  refine ⟨T.biUnion roots', ?_, ?_⟩
  · have hT : T.card = B * (2 * C + 1) ^ (D + 1) := by
      simp only [T, Finset.card_product, Nat.card_Icc, Fintype.card_piFinset, Int.card_Icc,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 2
      omega
    have hr : ∀ p ∈ T, (roots' p).card ≤ D := fun p _ =>
      Finset.card_image_le.trans <| (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
        natDegree_map_le.trans (w304486 _)
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ hr)).trans ?_
    rw [smul_eq_mul, hT]
    exact v708517 hΓ D B
  · intro K _ _ _ x hD hB
    obtain ⟨n, hn₀, hnB, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
    have w116156 : n ≤ B := by exact_mod_cast hnB.trans hB
    set a : K := n * x with ha
    have hconj : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ ((B * B : ℕ) : ℝ) := fun φ => by
      rw [ha, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      push_cast
      exact mul_le_mul (by exact_mod_cast w116156) ((w125495 x φ).trans hB)
        (norm_nonneg _) (by positivity)
    have w487169 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    have w795580 : (minpoly ℤ a).natDegree ≤ D := by
      rw [← (minpoly.monic hint).natDegree_map (algebraMap ℤ ℚ), ← w487169]
      exact (minpoly.natDegree_le a).trans hD
    have hcoeff : ∀ i, |(minpoly ℤ a).coeff i| ≤ C := fun i => by
      have h := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hconj i
      rw [w487169, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at h
      have hm : max ((B * B : ℕ) : ℝ) 1 ≤ ((B * B + 1 : ℕ) : ℝ) := by
        push_cast; exact max_le (by linarith) (by nlinarith)
      have hc : ((finrank ℚ K).choose (finrank ℚ K / 2) : ℝ) ≤ 2 ^ D := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hD)
      have hp : max ((B * B : ℕ) : ℝ) 1 ^ finrank ℚ K ≤ ((B * B + 1 : ℕ) : ℝ) ^ D :=
        (pow_le_pow_left₀ (by positivity) hm _).trans
          (pow_le_pow_right₀ (by push_cast; nlinarith) hD)
      have : (|(minpoly ℤ a).coeff i| : ℝ) ≤ (C : ℝ) := by
        refine h.trans ((mul_le_mul hp hc (by positivity) (by positivity)).trans ?_)
        simp [C, w560409]
      exact_mod_cast this
    let c : Fin (D + 1) → ℤ := fun i => (minpoly ℤ a).coeff i
    have w724196 : w569115 c = minpoly ℤ a := by
      rw [as_sum_range' (minpoly ℤ a) (D + 1) (by omega), w569115]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i ((minpoly ℤ a).coeff i)) (D + 1)
    have hn : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
    refine Finset.mem_biUnion.mpr ⟨(n, c), ?_, Finset.mem_image.mpr ⟨algebraMap K E a, ?_, ?_⟩⟩
    · simp only [T, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hn₀, w116156⟩, fun i => abs_le.mp (hcoeff i)⟩
    · rw [Multiset.mem_toFinset, w724196, mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def,
        ← algebraMap_int_eq, eval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
    · simp only [a, map_mul, map_natCast]
      exact mul_div_cancel_left₀ _ hn

end w387988.w430892
