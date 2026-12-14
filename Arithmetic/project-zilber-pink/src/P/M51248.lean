import P.M40798

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 v896959
open w439130.w906888 w439130.w906888.w487073
open Fintype (card)

private theorem w188650 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem w778085 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem w988879 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := w188650 hS.1 y
  have w759487 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (w188650 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (w778085 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le w759487 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem w854861 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := w988879 hS y
  nlinarith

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

private theorem w200403 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (v022012 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (w988879 hS y)))

private theorem w661882 (F : Type) [Field F] [NumberField F] : w370835 (0 : 𝓞 F) = 0 := by
  simp [w370835, w439130.v023688]

theorem w010710 : w455966 := by
  intro w947525 a G G' hS w560534 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with w964859
  set b := y + k with w749989
  set c := 4 * k with w215133
  have hc : 0 < c := by omega
  have w777486 : k ≤ b := by omega
  have w966832 : k ≤ c * b := w777486.trans (Nat.le_mul_of_pos_left b hc)
  have w275887 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := w200403 hS hk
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
  have hmono : w067547 (G y) F ≤ w067547 (G' y) F := (w451795 (G y)).2.2 _ (w854861 hS y)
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
        have e₂ : (g j : ℝ) * (w370835 (z (u j)) / (c * J)) = (g j * (w370835 (z (u j)) / J)) / c := by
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

end w439130.v274497
