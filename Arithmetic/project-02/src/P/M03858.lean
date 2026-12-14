import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

namespace v419745
variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w020453 (h : L.v502187) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have w004267 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast w004267.trans hρ

private theorem w531299 (h : L.v502187) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have w429335 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [w140411.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem w118969 (h : L.v502187) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.w883062.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have w377836 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := w020453 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have w004267 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have w766213 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have w801816 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.w963999
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [w140411.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [w140411.ε]; positivity
        gcongr
end v419745

open v419745 in
theorem w611934 : w156613 := by
  intro w869096 w501723 w694869 w389050 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk w971534 hD
    rep w002935 loc off w451665 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with w839225
  have two := w020453 h
  have cpos : 0 < c := by rw [w839225]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.w152852 (k⁻¹ • y) := w971534.smul k⁻¹
  obtain ⟨y₃, f₃, w560540, D₃, d₃⟩ :=
    A.w665973 (f1.v311397 c) (w560912.w750666 (k⁻¹ • y) c) 1
  have w501155 : w904492.w327685 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, w839225, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at w560540
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.w179796 k⁻¹ 0 y
    rw [w560912.w352774] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.v481252 g, w352097.w028290 w501155 g, ?_⟩, ?_⟩
  · change A.D (A.tow058570.v481252 g y₃) ≤ D
    rw [A.w316874 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).v311397 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.w969329 f1 c
      _ ≤ D := hD1
  refine (w869096 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.w987722.1
  have hπ' : L.π ≤ 1 / 1000 := h.w987722.2.1
  have m1 := (w389050 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have w568829 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [w568829] at m1
  have w080042 : L.S.w557519 P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := w694869 L.S P w E hP m1.1 hE.1
    have w951185 : 0 ≤ w113447 L.S a 0 := Real.sqrt_nonneg _
    have w238786 : w113447 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have w183657 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.w963999
      calc w113447 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ w951185 (w501723 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt w183657]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have w511275 : dist ((L.S.v749107 w a P E).v311397 c) (L.S.v749107 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := w118969 h w238786
      rwa [w839225, NNReal.coe_natCast]
    have d1 : dist (A.w420401 P y₃) (A.w420401 P ((k⁻¹ • y).v311397 c)) ≤ 2 := by
      refine ((A.w586893 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.w420401 P ((k⁻¹ • y).v311397 c)) ((L.S.v749107 w a P E).v311397 c) ≤ e := by
      rw [A.w757567]
      refine ((w560912.w743507 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.w420401 P y₃) (A.w420401 P ((k⁻¹ • y).v311397 c)) (L.S.v749107 w a P E),
      dist_triangle (A.w420401 P ((k⁻¹ • y).v311397 c)) ((L.S.v749107 w a P E).v311397 c) (L.S.v749107 w a P E)]
  have w773159 := (w389050 L.S P Z w a y₃ _ _ hP w080042).w305471 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := w002935 P hP
  have w126696 := (w389050 L.S P Z w a y₃ _ _ hP w773159).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    w451665 (by linarith)
  have w528707 : 0 ≤ L.S.w176568 (L.π + L.π + 100 * L.π) := by
    unfold v501792.w176568; positivity
  have w973725 := h.w987722.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have w677802 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.w176568 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.w176568 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := w531299 h
  refine (w389050 L.S P Z' w' a (g • y₃) _ _ hP w126696).w305471 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end w439130.w906888.w682013.v992012
