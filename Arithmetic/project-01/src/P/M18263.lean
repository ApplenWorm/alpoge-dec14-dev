import P.M58825

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 MvPolynomial
variable {g M : ℕ}

theorem w130663.mono {b b' : ℕ} (h : w130663 g M b) (hb : b ≤ b') : w130663 g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, w456038, w475049⟩ := d N₁ e; ⟨N, w456038, w475049.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem w509102.mono {c C C' : ℝ} (h : w509102 g c C) (hC : C ≤ C') : w509102 g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, w456038, w475049⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (w456038 a b).trans (by gcongr), w475049⟩

theorem v475981.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : v475981 g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : v475981 g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have w456038 : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have w475049 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans w456038, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, w624511⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (w624511 A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans w456038, p2⟩
  · rintro B ⟨w747348, Z, w583709, w462446⟩
    exact ⟨w747348, Z, w583709, fun i j => (w462446 i j).trans w475049⟩⟩

theorem w127202 (k x : ℕ) : w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w835149, pow_add]
    have h1 : 2 ^ w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ w731930 k x = z at h1 ⊢
    omega
theorem w716650 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, w781078]
    refine (w127202 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem w856438 (n : ℕ) {x b₁ b₂ δ e : ℕ} (w279451 : w524132 x) (x1 : b₁ ≤ x) (w838305 : b₂ ≤ x) (w862646 : δ ≤ x) (w023185 : e ≤ x) :
    (w731930 3 b₁ * (w731930 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ w731930 (n + 40) x := by
  have w223984 : w731930 3 b₁ ≤ w731930 (n + 31) x := (w566885 3 x1).trans (w249048 (by omega) x)
  have y2 : w731930 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ w731930 (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.v570375 w862646) Le.v952775) (Le.mul (Le.mul Le.v952775 (Le.v570375 x1)) (Le.v570375 w023185))) (Le.v570375 w838305)
    rw [show n + 31 = n + 27 + 4 from rfl, ← w506559 (n + 27) 4]
    exact w566885 _ (this w279451)
  have w739879 := w279451.w731930 (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← w506559 9]
  generalize w731930 (n + 31) x = y at *
  generalize w731930 3 b₁ = z at *
  generalize w731930 (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.v570375 w223984) (Le.add (Le.v570375 y2) Le.v952775)) Le.v952775
  exact this w739879

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w527224.w590911 T) : w424917 := by
  intro good frame w120055 w062138 w525304 w361913 w596958 eqn ht w040329 g M hM hd
  have w113447 := good g M hM hd
  generalize hb : E 20 M = b at w113447
  have w774495 := w113447.w641148
  obtain ⟨e1, e2⟩ := w596958 g M b w113447
  have lv : w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, hq g M hM⟩, w113447.w670872, _, e1⟩
  have h := ht g M _ lv ⟨w113447.mono (w633640 30 b), e1, (eqn g M b w113447 lv).mono (up le_rfl)⟩
  rw [w579519] at h
  have c := w040329 g M _ (w774495.E _) (w718892 _ w113447.w131021) hM (w718892 _ w113447.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [w579519] at c
  have lo := w113447.low.trans w113447.le.1
  have t := w525304 g M _ (w718892 _ lo) (w062138 g M b w113447)
  rw [w579519] at t
  have w460362 : (0 : ℝ) < N.v040221 g := by exact_mod_cast N.w546157 g
  have f := frame g M _ N.w794850 _ _ _ w113447.w441847 w113447.w670872 w113447.as (le_trans (by norm_num) (w774495.E _)) (w718892 _ w113447.le.1) (w718892 _ w113447.le.2)
    (one_div_pos.2 w460362) w113447.red.1 w113447.red.2.1 ((w120055 g _ b w774495 w113447.w131021 (one_div_pos.2 w460362)
      (by rw [one_div, inv_inv]; exact_mod_cast w113447.red.2.2)).mono (w956890 le_rfl)) c (w361913 g M _ hM (w718892 _ lo) t)
  have k : E 74 b ≤ w927159 M := by
    rw [← hb, w579519]
    exact (w716650 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (v791119 w774495 (Le.mul Le.v952775 (Le.v570375 le_rfl))) k)
  unfold w131897
  generalize w927159 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have w838305 : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have w862646 : δ ≤ δ + e + κ := by omega
  have w023185 : e ≤ δ + e + κ := by omega
  have w279451 : w524132 (δ + e + κ) := (w774495.E _).mono x1
  exact w856438 _ w279451 x1 w838305 w862646 w023185

end w299695
