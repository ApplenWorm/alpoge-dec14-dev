module
public import P.M49683

@[expose] public section

namespace w387988

open PowerSeries

private def w593266 (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma w042743 (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    w593266 N a ≤ w593266 N b := by
  unfold w593266; split_ifs <;> omega

private lemma w240440 (N : ℕ) (a b : ℤ) :
    w593266 N a + w593266 N b ≤ w593266 N (a + b) := by
  unfold w593266; split_ifs <;> omega

private def w029593 (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, w854518 H (w593266 N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def w181312 (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section w976848

variable {H N M : ℕ} (hW : w271538) (hH : 2 ≤ H)
include hW hH

private lemma w029593.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : w029593 H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    w029593 H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := w042743 N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma w029593.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : w029593 H N M d c A)
    (hB : w029593 H N M d' c' B) :
    w029593 H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w819663, -⟩ := hW H hH
  intro k hk
  have := w819663 A B (fun i => w593266 N ((i : ℤ) - d) + c)
    (fun j => w593266 N ((j : ℤ) - d') + c')
    (fun k => w593266 N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := w240440 N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma w029593.add {dA w187344 w929975 w010438 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : w029593 H N M dA w929975 A) (hB : w029593 H N M w187344 w010438 B)
    (w143579 : d ≤ dA) (w600512 : d ≤ w187344) (w970366 : w929975 ≤ c) (w536415 : w010438 ≤ c) :
    w029593 H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH w143579 w970366
  have hB' := hB.mono hW hH w600512 w536415
  obtain ⟨-, -, -, -, -, w081924, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact w081924 _ _ _ (hA' n hn) (hB' n hn)

private lemma w029593.v121055 {dA w187344 w929975 w010438 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : w029593 H N M dA w929975 A) (hB : w029593 H N M w187344 w010438 B)
    (w143579 : d ≤ dA) (w600512 : d ≤ w187344) (w970366 : w929975 ≤ c) (w536415 : w010438 ≤ c) :
    w029593 H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH w143579 w970366
  have hB' := hB.mono hW hH w600512 w536415
  obtain ⟨-, -, -, -, -, w081924, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact w081924 _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma w029593.w181312 {k : ℤ} (hk : k.natAbs ≤ H) :
    w029593 H N M 0 1 (w181312 k) := by
  obtain ⟨-, w579418, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [w387988.w181312, coeff_C]
  split_ifs with h
  · subst h
    simpa [w593266] using hconst k hk
  · exact w579418 _

private lemma w029593.X : w029593 H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, w579418, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [w593266] using hconst 1 (by omega)
  · exact w579418 _

private lemma w029593.v367928 {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : w029593 H N M d c A) (w573381 : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (w055025 : N ≤ H) :
    w029593 H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, w579418, -, -, -, -, -, w735892, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [w573381 _ h, zero_mul]
    exact w579418 _
  · have hb := w735892 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end w976848

private lemma w844868 {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (w573381 : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, w573381 (n + 1) (by omega), zero_mul]

private lemma w164903 (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    w685000 (j₀ : Polynomial ℚ) ψ =
      (w181312 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          w181312 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (w181312 a + X)) * (X * (w181312 a + X))) *
          ((ψ * (w181312 a + ψ)) * (ψ * (w181312 a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (w181312 1728 * w181312 g + w181312 b * ψ + ψ * ψ) *
          ((X * (w181312 a + X)) * (X * (w181312 a + X))) -
        derivative ψ * derivative ψ *
          (w181312 1728 * w181312 g + w181312 b * X + X * X) *
          ((ψ * (w181312 a + ψ)) * (ψ * (w181312 a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [w685000, w181312] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem w325705 : w674468 := by
  intro hW H N j₀ φ hj hN hH w055025 h0 h1 hk
  have w775326 : 2 ≤ H := by omega
  obtain ⟨hmono, w579418, w755456, -⟩ := hW H w775326
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with w712321
  have w573381 : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [w712321, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : w029593 H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [w712321, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact w579418 _
      · rw [h1]
        simpa [w593266] using w755456
      · have := hk n h2 hnN
        convert this using 2
        unfold w593266
        split_ifs <;> omega
    · exact w579418 _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have w898121 : N ≤ H := by omega
  have w477685 := hψ.v367928 hW w775326 w573381 hNM w898121
  have hv1 := w844868 w573381
  have w682118 := w477685.v367928 hW w775326 hv1 hNM w898121
  have w658379 := w682118.v367928 hW w775326 (w844868 hv1) hNM w898121
  obtain ⟨a, b, g, w161380⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases w161380 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases w161380 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases w161380 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : w029593 H N (N + 1) 1 1 X := w029593.X hW w775326
  have hA : w029593 H N (N + 1) 0 1 (w181312 a) := w029593.w181312 hW w775326 ha
  have hB : w029593 H N (N + 1) 0 1 (w181312 b) := w029593.w181312 hW w775326 hb
  have hG : w029593 H N (N + 1) 0 1 (w181312 g) := w029593.w181312 hW w775326 hg
  have h1728 : w029593 H N (N + 1) 0 1 (w181312 1728) :=
    w029593.w181312 hW w775326 (by norm_num; omega)
  have h2 : w029593 H N (N + 1) 0 1 (w181312 2) :=
    w029593.w181312 hW w775326 (by norm_num; omega)
  have h3 : w029593 H N (N + 1) 0 1 (w181312 3) :=
    w029593.w181312 hW w775326 (by norm_num; omega)
  have hD := w029593.v121055 hW w775326 (-2) 7
    (h2.mul hW w775326 hM (w477685.mul hW w775326 hM w658379))
    (h3.mul hW w775326 hM (w682118.mul hW w775326 hM w682118)) (by omega) (by omega) (by omega) (by omega)
  have w769764 := hXs.mul hW w775326 hM
    (w029593.add hW w775326 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have w768970 := hψ.mul hW w775326 hM
    (w029593.add hW w775326 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have w823531 := w769764.mul hW w775326 hM w769764
  have w743643 := w768970.mul hW w775326 hM w768970
  have w857782 := (hD.mul hW w775326 hM w823531).mul hW w775326 hM w743643
  have w568790 := h1728.mul hW w775326 hM hG
  have w611094 := w029593.add hW w775326 0 4
    (w029593.add hW w775326 0 3 w568790 (hB.mul hW w775326 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW w775326 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := w029593.add hW w775326 0 4
    (w029593.add hW w775326 0 3 w568790 (hB.mul hW w775326 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW w775326 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have w206190 := w477685.mul hW w775326 hM w477685
  have w944431 := ((w206190.mul hW w775326 hM w206190).mul hW w775326 hM w611094).mul hW w775326 hM w823531
  have w828013 := (w206190.mul hW w775326 hM hQx).mul hW w775326 hM w743643
  have w264725 := w029593.v121055 hW w775326 2 27
    (w029593.add hW w775326 2 26 w857782 w944431 (by omega) (by omega) (by omega) (by omega))
    w828013 (by omega) (by omega) (by omega) (by omega)
  rw [w164903 j₀ a b g w161380 ψ]
  refine hmono _ _ _ ?_ (w264725 (N + 1) le_rfl)
  unfold w593266
  split_ifs <;> omega

end w387988
