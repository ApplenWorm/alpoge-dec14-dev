module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Finset
open scoped MatrixGroups ModularForm

namespace w551822

theorem w997241 (M : ℕ) (σ σ' : SL(2, ℤ))
    (h : σ * σ'⁻¹ ∈ Gamma1 M ∨ -(σ * σ'⁻¹) ∈ Gamma1 M) :
    ((M : ℤ) ∣ σ 1 0 - σ' 1 0 ∧ (M : ℤ) ∣ σ 1 1 - σ' 1 1) ∨
      ((M : ℤ) ∣ σ 1 0 + σ' 1 0 ∧ (M : ℤ) ∣ σ 1 1 + σ' 1 1) := by
  set γ := σ * σ'⁻¹ with hγ
  have hσ : σ = γ * σ' := by rw [hγ, inv_mul_cancel_right]
  have w754179 : σ 1 0 = γ 1 0 * σ' 0 0 + γ 1 1 * σ' 1 0 := by
    rw [hσ]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have w206190 : σ 1 1 = γ 1 0 * σ' 0 1 + γ 1 1 * σ' 1 1 := by
    rw [hσ]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases h with h | h
  · rw [Gamma1_mem] at h
    obtain ⟨-, h1, h0⟩ := h
    have d0 : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have d1 : (M : ℤ) ∣ γ 1 1 - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp [h1])
    left
    constructor
    · rw [show σ 1 0 - σ' 1 0 = γ 1 0 * σ' 0 0 + (γ 1 1 - 1) * σ' 1 0 by rw [w754179]; ring]
      exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
    · rw [show σ 1 1 - σ' 1 1 = γ 1 0 * σ' 0 1 + (γ 1 1 - 1) * σ' 1 1 by rw [w206190]; ring]
      exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
  · rw [Gamma1_mem] at h
    obtain ⟨-, h1, h0⟩ := h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at h0 h1
    have d0 : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (neg_eq_zero.mp h0)
    have d1 : (M : ℤ) ∣ γ 1 1 + 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        push_cast
        rw [← neg_neg ((γ 1 1 : ℤ) : ZMod M), h1]
        ring)
    right
    constructor
    · rw [show σ 1 0 + σ' 1 0 = γ 1 0 * σ' 0 0 + (γ 1 1 + 1) * σ' 1 0 by rw [w754179]; ring]
      exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
    · rw [show σ 1 1 + σ' 1 1 = γ 1 0 * σ' 0 1 + (γ 1 1 + 1) * σ' 1 1 by rw [w206190]; ring]
      exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)

theorem w678265 (c d : ℤ) (h : Int.gcd c d = 1) :
    ∃ σ : SL(2, ℤ), σ 1 0 = c ∧ σ 1 1 = d := by
  have hb := Int.gcd_eq_gcd_ab c d
  rw [h] at hb
  refine ⟨⟨!![Int.gcdB c d, -Int.gcdA c d; c, d], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]
  push_cast at hb
  linarith

theorem w065489 (k : ℕ) :
    ∑ n ∈ Ioc 0 (2 * k + 3), (if n.Prime then 1 / (n : ℚ) ^ 2 else 0) ≤
      1 / 2 - 1 / (4 * ((k : ℚ) + 2)) := by
  induction k with
  | zero =>
    rw [show Ioc 0 (2 * 0 + 3) = {1, 2, 3} by decide]
    norm_num [Nat.prime_two, Nat.prime_three]
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 1 + 1 by ring, sum_Ioc_succ_top (by omega),
      sum_Ioc_succ_top (by omega)]
    have w000881 : ¬ (2 * k + 3 + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false w000881), add_zero]
    have hodd : ∀ n : ℕ, (n : ℚ) = 2 * k + 5 →
        (if n.Prime then 1 / (n : ℚ) ^ 2 else 0) ≤ 1 / (2 * (k : ℚ) + 5) ^ 2 := by
      intro n hn
      rw [hn]
      split_ifs
      · exact le_refl _
      · positivity
    have h5 := hodd (2 * k + 4 + 1) (by push_cast; ring)
    have key : (1 : ℚ) / (2 * k + 5) ^ 2 ≤
        1 / (4 * ((k : ℚ) + 2)) - 1 / (4 * (((k + 1 : ℕ) : ℚ) + 2)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      ring_nf
      nlinarith
    linarith

theorem w543230 (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (if n.Prime then 1 / (n : ℚ) ^ 2 else 0) ≤ 1 / 2 := by
  calc ∑ n ∈ Ioc 0 N, (if n.Prime then 1 / (n : ℚ) ^ 2 else 0)
      ≤ ∑ n ∈ Ioc 0 (2 * N + 3), (if n.Prime then 1 / (n : ℚ) ^ 2 else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun n _ _ => ?_
        split_ifs <;> positivity
    _ ≤ 1 / 2 - 1 / (4 * ((N : ℚ) + 2)) := w065489 N
    _ ≤ 1 / 2 := by
        have : (0 : ℚ) ≤ 1 / (4 * ((N : ℚ) + 2)) := by positivity
        linarith

theorem w301080 (K M : ℕ) :
    K * M ≤ 2 * #{p ∈ Ioc 0 K ×ˢ Ioc 0 M | Nat.Coprime p.1 p.2} := by
  have hsplit := card_filter_add_card_filter_not (s := Ioc 0 K ×ˢ Ioc 0 M)
    (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
  have hA : #(Ioc 0 K ×ˢ Ioc 0 M) = K * M := by simp
  have hsub : {p ∈ Ioc 0 K ×ˢ Ioc 0 M | ¬ Nat.Coprime p.1 p.2} ⊆
      {p ∈ Ioc 0 K | p.Prime}.biUnion
        (fun p => {c ∈ Ioc 0 K | p ∣ c} ×ˢ {d ∈ Ioc 0 M | p ∣ d}) := by
    intro x hx
    simp only [mem_filter, mem_product, mem_Ioc] at hx
    obtain ⟨⟨⟨hc0, w982931⟩, w579870, w944241⟩, hnc⟩ := hx
    have hp := Nat.minFac_prime hnc
    have hpc : (Nat.gcd x.1 x.2).minFac ∣ x.1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpd : (Nat.gcd x.1 x.2).minFac ∣ x.2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    simp only [mem_biUnion, mem_filter, mem_product, mem_Ioc]
    exact ⟨_, ⟨⟨hp.pos, (Nat.le_of_dvd hc0 hpc).trans w982931⟩, hp⟩, ⟨⟨hc0, w982931⟩, hpc⟩,
      ⟨w579870, w944241⟩, hpd⟩
  have w373821 : #{p ∈ Ioc 0 K ×ˢ Ioc 0 M | ¬ Nat.Coprime p.1 p.2} ≤
      ∑ p ∈ {p ∈ Ioc 0 K | p.Prime}, (K / p) * (M / p) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
    refine sum_congr rfl fun p _ => ?_
    rw [card_product, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  have hsum : 2 * ∑ p ∈ {p ∈ Ioc 0 K | p.Prime}, (K / p) * (M / p) ≤ K * M := by
    have hq : ((2 * ∑ p ∈ {p ∈ Ioc 0 K | p.Prime}, (K / p) * (M / p) : ℕ) : ℚ) ≤
        ((K * M : ℕ) : ℚ) := by
      push_cast
      calc (2 : ℚ) * ∑ p ∈ {p ∈ Ioc 0 K | p.Prime}, ((K / p : ℕ) : ℚ) * ((M / p : ℕ) : ℚ)
          ≤ 2 * ∑ p ∈ {p ∈ Ioc 0 K | p.Prime}, (K : ℚ) * M * (1 / (p : ℚ) ^ 2) := by
            gcongr 2 * ?_
            refine sum_le_sum fun p _ => ?_
            calc ((K / p : ℕ) : ℚ) * ((M / p : ℕ) : ℚ) ≤ ((K : ℚ) / p) * ((M : ℚ) / p) := by
                  gcongr <;> exact Nat.cast_div_le
              _ = (K : ℚ) * M * (1 / (p : ℚ) ^ 2) := by ring
        _ = 2 * ((K : ℚ) * M * ∑ n ∈ Ioc 0 K, (if n.Prime then 1 / (n : ℚ) ^ 2 else 0)) := by
            rw [← mul_sum, sum_filter]
        _ ≤ 2 * ((K : ℚ) * M * (1 / 2)) := by
            gcongr
            exact w543230 K
        _ = (K : ℚ) * M := by ring
    exact_mod_cast hq
  generalize K * M = t at *
  omega

end w551822

theorem w109573 : w551822 := by
  intro M hM
  by_cases hM3 : M ≤ 2
  · refine ⟨{1}, ?_, ?_⟩
    · rw [card_singleton]; interval_cases M <;> norm_num
    · intro σ hσ σ' hσ' _
      rw [mem_singleton] at hσ hσ'
      rw [hσ, hσ']
  push Not at hM3
  set K := (M - 1) / 2 with hK
  set P := {p ∈ Ioc 0 K ×ˢ Ioc 0 M | Nat.Coprime p.1 p.2} with hP
  have hex : ∀ p ∈ P, ∃ σ : SL(2, ℤ), σ 1 0 = p.1 ∧ σ 1 1 = p.2 := by
    intro p hp
    simp only [hP, mem_filter] at hp
    exact w551822.w678265 _ _ (by rw [Int.gcd_natCast_natCast]; exact hp.2)
  choose! f hf using hex
  have hinj : Set.InjOn f P := by
    intro p hp q hq hpq
    have h1 := (hf p hp).1
    have h2 := (hf p hp).2
    have h3 := (hf q hq).1
    have h4 := (hf q hq).2
    rw [hpq] at h1 h2
    exact Prod.ext (by exact_mod_cast h1.symm.trans h3) (by exact_mod_cast h2.symm.trans h4)
  refine ⟨P.image f, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    have h : K * M ≤ 2 * #P := w551822.w301080 K M
    have w315479 : M ≤ 4 * K := by omega
    have := Nat.mul_le_mul_right M w315479
    rw [sq]
    linarith
  · intro σ hσ σ' hσ' hrel
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hσ
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hσ'
    have w527694 := hp
    have hqm := hq
    simp only [hP, mem_filter, mem_product, mem_Ioc] at w527694 hqm
    obtain ⟨w460302, w039721⟩ := hf p hp
    obtain ⟨w511248, w212892⟩ := hf q hq
    rcases w551822.w997241 M _ _ hrel with ⟨h0, h1⟩ | ⟨h0, -⟩
    · rw [w460302, w511248] at h0
      rw [w039721, w212892] at h1
      have e0 := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; omega)
      have e1 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      have hpq : p = q := Prod.ext (by omega) (by omega)
      rw [hpq]
    · rw [w460302, w511248] at h0
      have e0 := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; omega)
      omega

end w387988
