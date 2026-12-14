import P.M06603

noncomputable section
namespace w439130.v861911
open NumberField Height MvPolynomial Module

namespace w540074

theorem w441119 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem w073381 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ w743146 β Λ x := by
  unfold w743146
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem w146736 {q m m' : ℕ} (h : m ≤ m') : w929594 q m ≤ w929594 q m' := by
  unfold w929594 w032286
  gcongr

theorem w720518 (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * w724329 (w892801 e (w297667 n) (w297667 n)) ≤ v739766 e n := by
  unfold v739766
  omega

theorem w479709 (e : ℕ → ℕ) (n : ℕ) : w297667 n + 1 + 8 * (n + 1) ^ 3 ≤ v739766 e n := by
  unfold v739766
  omega

theorem w919145 (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    w297667 n + 1 + w929594 3 (N + 2) * (N + 1) ≤ v739766 e n := by
  have h : w929594 3 (N + 2) * (N + 1) ≤ w929594 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (w146736 (by omega)) (by omega)
  unfold v739766
  omega

theorem w406288 {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem w630029 {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem w122127 (hS : w063824) (w045661 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : w606046 w045661 𝒟 e B C) : w769028 w045661 𝒟 (v739766 e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have w401770 : 0 ≤ w913095 ρ := logHeight_nonneg _
  have w732630 : 0 ≤ w913095 s.σ := logHeight_nonneg _
  have hP := w073381 (fun _ : τ => ()) Λ z
  have hD := w441119 F
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have w819175 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w815056 : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have w846707 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have w416294 : (0 : ℝ) ≤ (w297667 n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, w217862⟩
  · have hS1 : ((n : ℝ) + 1) * (w724329 (w892801 e (w297667 n) (w297667 n)) : ℝ) ≤ v739766 e n := by
      exact_mod_cast w720518 e n
    have := w630029 (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) w143865 h0 hI (add_nonneg w401770 w579870)
      (Y := w913095 ρ + w913095 s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((w297667 n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ v739766 e n := by
      exact_mod_cast w479709 e n
    have key := w406288 (r := (s.k / s.m : ℝ)) (c := w913095 s.σ) w094685 hm1 h0
      (R := ((w297667 n : ℝ) + 1) * w913095 ρ + w743146 (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg w416294 zero_le_one) w401770; have := mul_nonneg hn3 w579870; linarith) w732630 w846707 (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((w297667 n : ℝ) + 1) * w913095 ρ ≤ v739766 e n * w913095 ρ :=
      mul_le_mul_of_nonneg_right (by linarith) w401770
    have a2 : w913095 s.σ ≤ v739766 e n * w913095 s.σ :=
      le_mul_of_one_le_left w732630 (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ v739766 e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) w579870
    linarith

theorem w753821 (w876472 : w159059) (w045661 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : w606046 w045661 𝒟 e B C) : w323127 w045661 𝒟 (v739766 e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG w387345 hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have w736210 : 0 ≤ w913095 (fun _ : Unit => G) := logHeight_nonneg _
  have hP := w073381 (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := w441119 F
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have w819175 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w815254 : (N : ℝ) ≤ n := by exact_mod_cast hN
  have w561839 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have w846707 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, w217862⟩
  · have hS1 : ((n : ℝ) + 1) * (w724329 (w892801 e (w297667 n) (w297667 n)) : ℝ) ≤ v739766 e n := by
      exact_mod_cast w720518 e n
    have := w630029 (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) w143865 h0 hI (add_nonneg w736210 w579870)
      (Y := w913095 (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨w094685, hHL⟩ := w876472 N F Λ G z q y hG w387345 hΛ hz hq hy hli
    have w255358 : (q : ℝ) = 1 := by exact_mod_cast w094685
    rw [w255358] at w217862
    have hK : (((w297667 n + 1 + w929594 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ v739766 e n := by
      exact_mod_cast w919145 e hN
    push_cast at hK hHL
    have a1 : ((w297667 n : ℝ) + 1 + (w929594 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (w913095 (fun _ : Unit => G) + finrank ℚ F) ≤
        v739766 e n * (w913095 (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg w736210 w579870)
    have a2 : (0 : ℝ) ≤ ((w297667 n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) w579870
    linarith

end w540074

theorem w819574 : w540074 := fun hS w876472 w045661 𝒟 e B C hL =>
  ⟨w540074.w122127 hS w045661 𝒟 e B C hL, w540074.w753821 w876472 w045661 𝒟 e B C hL⟩

end w439130.v861911
