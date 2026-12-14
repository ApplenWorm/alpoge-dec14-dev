module
public import P.M49717

public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real Filter Topology

private lemma w016251 {q : ℕ} (hq : 0 < q) : w073897 X q = 1 := by
  unfold w073897
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext m
  simp only [eval_X, mem_filter, mem_range, mem_singleton, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hm, hd⟩
    exact Nat.eq_zero_of_dvd_of_lt hd hm
  · rintro rfl
    exact ⟨hq, dvd_zero q⟩

private def w775993 (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹)

private lemma w067079 :
    Tendsto w775993 atTop (𝓝 (6 / π ^ 2)) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hz := (riemannZeta_eulerProduct hs).inv₀ (by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast pi_ne_zero)) (by norm_num))
  rw [riemannZeta_two] at hz
  have w795422 := (Complex.continuous_re.tendsto _).comp hz
  have key : ∀ n : ℕ, ((∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹) =
      ((w775993 n : ℝ) : ℂ) := by
    intro n
    rw [← Finset.prod_inv_distrib]
    simp only [inv_inv, w775993, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.cpow_neg, Complex.cpow_ofNat]
  have w107972 : ((((π : ℂ) ^ 2 / 6)⁻¹).re) = 6 / π ^ 2 := by
    rw [inv_div, show (6 : ℂ) / (π : ℂ) ^ 2 = ((6 / π ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [w107972] at w795422
  refine w795422.congr (fun n => ?_)
  simp only [Function.comp_apply, key, Complex.ofReal_re]

private lemma w100627 (p : ℕ) :
    0 ≤ 1 - ((p : ℝ) ^ 2)⁻¹ ∧ 1 - ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine ⟨?_, by simp [inv_nonneg]⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)

private lemma w155068 : Antitone w775993 := by
  intro m n hmn
  unfold w775993
  have hsub : Nat.primesBelow m ⊆ Nat.primesBelow n := by
    intro p hp
    simp only [Nat.primesBelow, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hmn, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p _ => (w100627 p).1) ?_
  exact Finset.prod_le_one₀ (fun p _ => (w100627 p).1)
    (fun p _ => (w100627 p).2)

theorem w625841 : w201488 := by
  unfold w201488 w378734
  have hfac : ∀ z : ℕ, (∏ p ∈ (range (z + 1)).filter Nat.Prime,
      (1 - (w073897 X (p ^ 2) : ℝ) / (p : ℝ) ^ 2)) =
        w775993 (z + 1) := by
    intro z
    unfold w775993 Nat.primesBelow
    refine prod_congr rfl fun p hp => ?_
    have hp0 : 0 < p ^ 2 := pow_pos (mem_filter.mp hp).2.pos 2
    rw [w016251 hp0, Nat.cast_one, one_div]
  simp only [hfac]
  have hanti : Antitone fun z : ℕ => w775993 (z + 1) :=
    fun a b hab => w155068 (Nat.add_le_add_right hab 1)
  have hbdd : BddBelow (Set.range fun z : ℕ => w775993 (z + 1)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact prod_nonneg fun p _ => (w100627 p).1⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd)
    (w067079.comp (tendsto_add_atTop_nat 1))

end w387988.w703637
