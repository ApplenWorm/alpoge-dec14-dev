import P.M30886

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 v896959
open w439130.w906888 w439130.w906888.w487073
open Fintype (card)

private theorem v022012 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have w809222 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have w694113 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [w694113]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have w033666 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [w033666, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem w200403 {G G' : ℕ → ℕ} {k y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y)
    (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (v022012 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) hE))

private theorem w802186 {G G' : ℕ → ℕ} {y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y) :
    G y ≤ G' y := by
  nlinarith

private theorem w661882 (F : Type) [Field F] [NumberField F] : w370835 (0 : 𝓞 F) = 0 := by
  simp [w370835, w439130.v023688]

private theorem w489241 (w947525 : w155274) {G G' : ℕ → ℕ}
    (hG : ∀ y, (2 * y + 3) * G y + 1 ≤ G' y) (w560534 : v274497.w274498 G) :
    v274497.w225078 G' := by
  intro ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with w964859
  set b := y + k with w749989
  set c := 4 * k with w215133
  have hc : 0 < c := by omega
  have w777486 : k ≤ b := by omega
  have w966832 : k ≤ c * b := w777486.trans (Nat.le_mul_of_pos_left b hc)
  have w275887 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := w200403 (hG y) hk
  set Q : ℕ := (c * b + 2) ^ G y with w282223
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M w721173 hz hr hg hM w354958
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, w451795⟩ := w947525 F
  have w831488 : 1 ≤ w067547 (G y) F := (w451795 (G y)).1
  have hmono : w067547 (G y) F ≤ w067547 (G' y) F :=
    (w451795 (G y)).2.2 _ (w802186 (hG y))
  have w451196 := scale _ w721173
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have w578897 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [w215133]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have w303204 : J ≤ c * J := by nlinarith
  have w051119 : (k : ℝ) ≤ b := by exact_mod_cast w777486
  have w205450 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have w285666 : ((c * b + 2 : ℕ) : ℝ) ^ G y * w067547 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [w282223]; push_cast; ring
    rw [e]
    nlinarith
  have hC := w560534 F ι κ n s y (c * b) (c * J) le_rfl w275887 hn (by exact_mod_cast w285666)
  obtain ⟨p, hp, σ, w729626, hkp, w532567⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans w966832, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ w168457 ((r i).coeff a) := w439130.v896959.w779849 _
      have h2 : (Q : ℝ) * w168457 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans w303204)
    (fun j hj => by
      obtain ⟨hg1, w528902, hγ⟩ := hg j hj
      refine ⟨hg1.trans w966832, fun h0 => ?_, div_nonneg w528902 hcpos.le, ?_⟩
      · rw [h0, w661882, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (w370835 (z (u j)) / (c * J)) =
            (g j * (w370835 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [w205450]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left w051119 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [w205450]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) w303204 w632629.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, w729626, lt_of_le_of_lt w966832 hkp, fun P hP =>
    w532567 P (w439130.w966260.Core.w744572 p _ n w966832 hcpos _ _ γ _ s hP)⟩

private theorem w429678 (w727006 : w575420) (y : ℕ) :
    (2 * y + 3) * v538031 0 1 y + 1 ≤ (y + 2) ^ (6 * 10 ^ 18) := by
  have h1 : v538031 0 1 y ≤ (0 + y + 2) ^ (0 + 11) ^ (2 * 9) := by
    unfold v538031
    rw [pow_one]
    exact (w727006 0).2.1 9 y
  rw [zero_add, zero_add] at h1
  set E : ℕ := 11 ^ (2 * 9) with hE
  have w238992 : E + 2 ≤ 6 * 10 ^ 18 := by rw [hE]; norm_num
  set X : ℕ := (y + 2) ^ E with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hsq : (y + 2) ^ (E + 2) = (y + 2) ^ 2 * X := by rw [pow_add, mul_comm]
  calc (2 * y + 3) * v538031 0 1 y + 1 ≤ (2 * y + 3) * X + 1 := by gcongr
    _ ≤ (y + 2) ^ 2 * X := by nlinarith [Nat.zero_le (y * y * X)]
    _ = (y + 2) ^ (E + 2) := hsq.symm
    _ ≤ (y + 2) ^ (6 * 10 ^ 18) := Nat.pow_le_pow_right (by omega)  w238992

theorem w359747 : w442511 := fun w947525 w620917 w560534 =>
  w489241 w947525 (w429678 w620917) w560534

end w439130.w078010
