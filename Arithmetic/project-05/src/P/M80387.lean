module
public import P.M34985

@[expose] public section

noncomputable section

namespace w439130.w409989

open w351061 w387988

namespace w257073

theorem w091244 (hP : w168232) (x N : ℕ) (S : Set ℕ)
    (hS : ∀ n ∈ S, ∃ a b c d : ℕ, n = a ^ 2 * b ^ 3 ∧ d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 ∧
      1 ≤ a ∧ a ≤ x ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ d ∧ d ≤ N) :
    S.ncard ≤ N * N * (Nat.log 2 x + 1) := by
  classical
  let A : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 x).filter (fun a => ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1)
  let T : Finset ℕ := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion
    (fun p => (A p).image (fun a => a ^ 2 * p.1 ^ 3))
  have hST : S ⊆ (T : Set ℕ) := by
    intro n hn
    obtain ⟨a, b, c, d, rfl, hc, w350689, hax, hb1, w369194, w110546, w490760⟩ := hS n hn
    simp only [T, A, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, exists_prop]
    exact ⟨(b, d), ⟨⟨hb1, w369194⟩, w110546, w490760⟩, a, ⟨⟨w350689, hax⟩, c, hc⟩, rfl⟩
  have hA : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (A p).card ≤ Nat.log 2 x + 1 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have h := hP p.1 p.2 x (by omega) (by omega)
    have w181343 : ((A p : Finset ℕ) : Set ℕ) =
        {a : ℕ | 1 ≤ a ∧ a ≤ x ∧ ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1} := by
      ext a
      simp [A, and_assoc]
    rw [← w181343, Set.ncard_coe_finset] at h
    exact h
  calc S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hST (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((A p).image (fun a => a ^ 2 * p.1 ^ 3)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (Nat.log 2 x + 1) :=
      Finset.sum_le_sum fun p hp => Finset.card_image_le.trans (hA p hp)
    _ = N * N * (Nat.log 2 x + 1) := by simp

theorem w381418 (δ : ℝ) (hδ : 0 < δ) (x : ℕ) (hx : 1 ≤ x) :
    ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ := by
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w462571 : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have w463900 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) w462571
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hle : Real.log x ≤ (x : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have h1 : (1 : ℝ) ≤ (x : ℝ) ^ δ := Real.one_le_rpow hx0 hδ.le
  have hL : (Nat.log 2 x : ℝ) ≤ 1 / (δ * Real.log 2) * (x : ℝ) ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have : (x : ℝ) ^ δ / δ * δ = (x : ℝ) ^ δ := div_mul_cancel₀ _ hδ.ne'
    nlinarith
  nlinarith

theorem w515667 (δ y B : ℝ) (hδ : 0 ≤ δ) (hy : 1 ≤ y) (h : y ^ ((1 + δ) / 2) ≤ B) :
    y ≤ B ^ 2 := by
  have h1 : y ^ ((1 : ℝ) / 2) ≤ y ^ ((1 + δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : Real.sqrt y ≤ B := h1.trans h
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt (by linarith)).symm
    _ ≤ B * B := mul_le_mul hs hs hs0 (hs0.trans hs)
    _ = B ^ 2 := (sq B).symm

end w257073

open w257073 in
theorem w377811 : w257073 := by
  intro w641307 hP w548096 habc ε hε
  set δ : ℝ := ε / 5 with w930953
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := habc δ hδ
  refine ⟨K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1), fun x hx => ?_⟩
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have w646646 : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le w646646
  have w725415 := w091244 hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, w778847⟩
      obtain ⟨a, b, rfl⟩ := w641307 _ hpn
      obtain ⟨c, d, hcd⟩ := w641307 _ w778847
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have hab := w548096 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
      have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
        have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
        exact_mod_cast this
      have w676610 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
        have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
        exact_mod_cast this
      have hpos : 0 < ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
      have hK0 : 0 ≤ K := by
        by_contra hK'
        replace hK' := lt_of_not_ge hK'
        have h1 : 0 < ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith
      have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
        hab.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
      have w550195 : ((b * d : ℕ) : ℝ) ≤ M := w515667 δ _ _ hδ.le w676610 hB
      have w369194 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans w550195
      have w490760 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans w550195
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, w369194, Nat.pos_of_ne_zero hd, w490760⟩)
  have w979154 : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast w725415
  have w463900 := w381418 δ hδ x hx
  have w238005 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [w930953]
    push_cast
    ring
  have w775561 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w262360 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := w979154
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM w595136 w646646) w463900 w262360 (mul_nonneg w646646 w646646)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [w775561]; ring
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ ε := by rw [w238005]

end w439130.w409989
