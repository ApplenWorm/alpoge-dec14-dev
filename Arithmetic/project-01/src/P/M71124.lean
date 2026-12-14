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
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le w331914, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) w331914
  have w858269 : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, w858269, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def w972846 (C μ : ℕ) : ℕ := 2 * μ * w383179 C + 1

lemma w741925 {μ X k k' : ℕ} (w310890 : 0 < μ) (w450000 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * w383179 C + 2) * μ ≤ X) : w383179 C * k + 1 ≤ w972846 C μ * k' ∧ w972846 C μ * k' + w383179 C * k + 1 ≤ X * k' ∧
      w972846 C μ * (k' + 1) ≤ 2 * (2 * w383179 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (w383179 C) h2
  have a2 := Nat.mul_le_mul_left (w383179 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have w560602 : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ w310890
  have w531508 : w972846 C μ * (k' + 1) ≤ w972846 C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [w972846] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma v538031 (H : w234013 x c c₂ C) (H' : w739545 x C C') (E : w038836 V w196953 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (w040329 : c ≤ x)
    (xC : x ≤ C) (w234067 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (w575353 : 0 < r) (w310890 : 0 < μ)
    (hX : (4 * w383179 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : w553964 (x ^ l * w₀ * (x ^ r * (w383179 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (w169478 : n ≤ κ)
    (w690720 : r * C + 1 ≤ κ) (w505829 : w972846 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    v752461 V w196953 T h i₀ i₁ K (w383179 C) μ (3 * r) (32 * (2 * w383179 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * w972846 C μ * x ^ r * w383179 C)) k₀ W₀ v₁ := by
  intro i W k hi hk w602379 hW w573381 hD
  have w682172 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans w040329
  have w905631 : 1 ≤ Λ := (w362215 _).trans hΛ
  have w035916 : 60 ≤ w383179 C := Nat.le_add_left _ _
  have w819587 : κ ≤ k / μ := (Nat.le_div_iff_mul_le w310890).2 (by omega)
  have w456038 := Nat.mul_div_le k μ
  have w119288 := Nat.lt_mul_div_succ k w310890
  generalize k / μ = k' at *
  have w450000 : 0 < k' := by omega
  have w475049 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ w450000]
  have w303567 : k' ≤ k := (Nat.le_mul_of_pos_left _ w310890).trans w456038
  obtain ⟨l1, w079641, w166225⟩ := w741925 w310890 w450000 w456038 w475049 hX
  obtain ⟨w, w247127, w187560, w850106, w392929, w705478⟩ := w594267 (C := C) (r := r) E.2.2.2.1 (w169478.trans w819587) (w690720.trans w819587)
  have w763331 : 0 < w972846 C μ := Nat.succ_pos _
  generalize w972846 C μ = L at *
  have w703180 : 0 < w₀ := by omega
  have w399482 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ w505829 w399482
  have w564077 : 0 < β := by omega
  obtain ⟨B, G, w858269, w400965, g1, g2, w731638, w969539, w120277⟩ := w951764 (by positivity) w763331
    (w505829.trans (Nat.pow_le_pow_right two_pos w819587)) w303567
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at w969539 w120277
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * w383179 C * w907786 W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (w907786 W k), ← hR] at hD ⊢
  have w231367 : w ≤ w383179 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ w303567)
  have w747348 : L * k' + w383179 C * k + 1 ≤ b := w079641.trans (hb ▸ Nat.mul_le_mul_left _ w392929)
  have w583709 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have w462446 : b ≤ x ^ r * (w383179 C * T) := by rw [hb]; gcongr; exact w231367.trans (by gcongr)
  have w810668 : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k w035916; omega
  have w285968 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k w035916; omega
  have w588463 : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (w383179 C * (k + 1))) := by
          rw [hb]; gcongr; exact w231367.trans (by gcongr; omega)
      _ = R := by rw [hR, w907786]; ring
  have w678882 : w907786 W k ≤ W * L * (2 * g) * w :=
    calc w907786 W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact w285968.trans (Nat.mul_le_mul_left _ w392929)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← w731638]; ring
  have w355143 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (w383179 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (w383179 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, w907786]; ring
  have w308250 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ w905631
  have w234013 : W ≤ W * L := Nat.le_mul_of_pos_right _ w763331
  have w016228 : W ≤ W * L * G := w234013.trans (Nat.le_mul_of_pos_right _ w400965)
  refine ⟨c ^ r * (W * L * G), w016228.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp w720778 => ?_⟩
  · calc w907786 W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [w907786]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact w285968.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [w907786, e0]; ring
  · calc 2 * w907786 (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [w907786, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * w383179 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [w907786]; ring
  have w121947 : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have w694113 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have w033666 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have w393090 : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ w564077
  have w002667 : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have w817409 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (w033666 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (w573381.trans w678882)
  have w277002 : 0 < b := by omega
  have w095679 : w553964 (β * b) ≤ Λ := (w168669 (Nat.mul_le_mul_left _ w462446)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have w074002 : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have w561525 : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have w053045 := w813447 H E c1 w040329 xC w234067 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) w247127 w187560 w850106 w705478 hi
    (by omega) (w033666 ▸ g2) (hW₁.trans (hW.trans w016228)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact w588463)
    w355143 (by omega)
    (hb ▸ (w168669 (Nat.le_mul_of_pos_left _ w564077)).trans w095679) w720778
  have w809348 := w026041 H' E (i := i + (p.f670928 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ w277002)) (hW₂.trans (hW.trans w234013))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ w583709))) (e2 ▸ w588463) (by omega) (w694113 ▸ w095679)
  rw [w694113] at w809348
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at w053045
  have w931005 := w197687 (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) w564077 w858269
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 w747348 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) w053045 w809348 (w831214 E.1 hi (by simp only [w223006, w601501]; omega))
  refine w450218.mono w931005 ?_ (w831214 E.1 hi (by simp only [w223006, w601501]; omega)) le_rfl le_rfl le_rfl
  have w771037 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888, w601501, w121947, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end w147677
end
end w357961.v810778
