module

public import P.M61071

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace w147677

variable {V : Val} {w196953 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def w907786 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def v752461 (V : Val) (w196953 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ w907786 W k → D * w907786 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ w907786 W k ≤ w907786 W' (k / μ) ∧ 2 * w907786 W' (k / μ) ≤ A * w907786 W k ∧
      ∀ p : w926654, i + (p.f670928 + E) ≤ i₁ → w450218 w196953 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        w450218 w196953 T h i (p + w601501 K E (D * w907786 W k)) W (2 ^ (2 * k)) (b * k)

lemma w951764 {γ L k k' : ℕ} (w331914 : 0 < γ) (w763331 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ w763331).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM w331914)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) w331914
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM w331914, by positivity,
    (Nat.le_div_iff_mul_le w331914).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def w972846 (C μ : ℕ) : ℕ := 2 * μ * w383179 C + 1

lemma w741925 {μ X k k' : ℕ} (w310890 : 0 < μ) (w450000 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * w383179 C + 2) * μ ≤ X) : w383179 C * k + 1 ≤ w972846 C μ * k' ∧
      w972846 C μ * k' + w383179 C * k + 1 ≤ X * k' ∧
      w972846 C μ * (k' + 1) ≤ 2 * (2 * w383179 C + 1) * (k + 1) := by
  unfold w972846
  generalize w383179 C = c at *
  have w560602 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ w450000
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (w560602.trans h1)]

set_option maxHeartbeats 1000000 in
lemma v538031 (H : w234013 x c c₂ C) (H' : w739545 x C C') (E : w038836 V w196953 x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (w040329 : c ≤ x) (xC : x ≤ C) (w234067 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (w575353 : 0 < r)
    (w310890 : 0 < μ) (hX : (4 * w383179 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : w553964 (x ^ l * w₀ * (x ^ r * (w383179 C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (w169478 : n ≤ κ) (w690720 : r * C + 1 ≤ κ)
    (w505829 : w972846 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    v752461 V w196953 T h i₀ i₁ K (w383179 C) μ (3 * r) (32 * (2 * w383179 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * w972846 C μ * x ^ r * w383179 C)) k₀ W₀ v₁ := by
  intro i W k hi hk w602379 hW w573381 hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have w795835 := E.2.2.1
  have x0 : 0 < x := by omega
  have w230289 := Nat.pow_le_pow_left w040329 r
  have w379701 : 0 < c ^ r := pow_pos (by omega) r
  have w970999 : 0 < c₂ ^ r := pow_pos (by omega) r
  have w035916 : 60 ≤ w383179 C := by unfold w383179; omega
  have w905631 : 0 < Λ := (w362215 _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have w882351 : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have w053627 : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k w310890
  have w896118 : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le w310890).2 (by omega)
  have w058584 : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have w450000 : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ w450000
  obtain ⟨L1, L2, w556393⟩ := w741925 (C := C) (X := x ^ r) w310890 w450000 w882351 (by linarith) hX
  obtain ⟨w, w653346, w310665, w932404, w368782, hwc⟩ :=
    w594267 (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := w972846 C μ with hL
  have w763331 : 0 < L := by rw [hL]; unfold w972846; omega
  have w564077 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, w858269, w400965, w493937, w775557, hG, w417284, w688451⟩ := w951764 (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) w970999) w763331 (w505829.trans (Nat.pow_le_pow_right (by norm_num) w896118)) w058584
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * w383179 C * w907786 W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * w383179 C), hR] at hD ⊢
  have w862522 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k w035916; omega
  have w738511 : w ≤ w383179 C * T := by have := Nat.mul_le_mul_left (w383179 C) (w058584.trans w602379); omega
  have hv₀ : (C' + 1) * v₀ ≤ w907786 W k := hv₁.trans w573381
  have hvol : w907786 W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (w862522.trans (Nat.mul_le_mul_left L w368782))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold w907786; linarith
  have w396276 : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (w383179 C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ w383179 C * (k + 1) by omega) w688451)
    rw [← hR]; unfold w907786; linarith
  have w344415 : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) w368782; have := Nat.mul_le_mul_right k w035916; omega
  have w512847 : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have w376869 : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have w600442 := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) w905631
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C w575353; omega
  have w176489 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have w553929 := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have w804568 := Nat.mul_le_mul_left (8 * (W * L * w383179 C * 2 ^ (2 * k)))
    (Nat.mul_le_mul w230289 (show k' ≤ k + 1 by omega))
  have w360717 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have w369358 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) w344415)
  have w772803 := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) w344415
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (w383179 C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (w383179 C * k')) := by rw [← hG]; ring
  have hle (q : w926654) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp w720778 => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) w379701,
      Nat.le_mul_of_pos_right W (Nat.mul_pos w763331 w400965)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) w379701
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold w907786; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) w556393
    unfold w907786; rw [e1]; linarith
  have S := w813447 H E c1 w040329 xC w234067 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) w653346 w310665
    w932404 hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos w763331 w400965)])
    (by linarith [Nat.mul_le_mul w858269 (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold w907786; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((w168669 ((Nat.mul_le_mul_left _ w738511).trans (Nat.le_mul_of_pos_left _ w564077))).trans hΛ) w720778
  have w488775 := w026041 H' E (i := i + (p.f670928 + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W w763331))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R w176489).trans hD))
    ((w168669 ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w738511)))).trans hΛ)
  have Rx := w197687 (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := w383179 C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + w601501 K (3 * r) ((r * C + 2) * Λ * R))
    (q := w601501 K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos w970999 w400965) w564077 w858269 (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ w368782)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) w970999, Nat.zero_le (B * (x ^ l * w₀))])
    (w512847.trans (by rw [w376869]; omega))
    (by linarith) (by linarith)
    (v505362.mono S (hle _) (w831214 E.1 hi (by simp only [w223006, w601501]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (v505362.mono w488775 (hle _) (w831214 E.1 (by simp only [w223006, w601501]; omega)
      (by simp only [w223006, w601501]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (w831214 E.1 hi (by simp only [w223006, w601501]; omega))
  refine w450218.mono Rx ?_ (w831214 E.1 hi (by simp only [w223006, w601501]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 w905631)
  simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888, w601501]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end w147677
end
end w357961.v810778
