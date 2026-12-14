module

public import P.M37473
import P.M92858
import P.M74619
import P.M13212

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w181844

private theorem w011810 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem w522070 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem w222813 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem w588977 (s : Sc) (n C₀ k : ℕ) : s.v929462 n C₀ ≤ s.v115716 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem w805347 {s : Sc} {n C₀ p : ℕ} (h : v037641 s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.w687699 (2 * a)) = s.w485201 a * s.lam := by
  have ht : 0 < s.t := by linarith [h.w115822]
  rw [(h.w886673 _).2, Sc.w485201, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.w885716).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem w592151 : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → W.M.F), w681938 T j δ yo →
    w949109 T s j δ (s.v115716 n C₀ (ex n j)) yo →
    w286200 T j (10 * δ + 1) (2 * s.v115716 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [w807532 n h₀, w742222 n (by omega : 1 ≤ C₀)]
    with s hN w604799 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.w289578 (w222813 n j)
  have w104601 : ∀ Y : w131897 → ZMod (s.v115716 n C₀ (ex n j)), w369767 Y → ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n),
      w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 _ (w136914 Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (w604799 _ Y (by rw [w522070 n j]; exact w588977 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, w087680, -⟩ := w264918 (ZMod (s.v115716 n C₀ (ex n j + 1)))
      (Z := fun _ : w131897 => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', w143549, w833858⟩ := w264918 (ZMod (s.v115716 n C₀ (ex n j + 1))) w087680.1
    exact dist_nonneg.trans (hS.up E' E (w291054 w143549 w087680 w833858))
  have hm : (2 * s.v115716 n C₀ (ex n (j + 1) + 1) : ℝ) / s.v115716 n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.v463046 (Nat.cast_pos.2 (by have := s.w361384 n C₀ (ex n j); omega))
      (by rw [w011810 hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (w570740 h hj hq hS hP w104601 hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (w864302 h hj hq hS hP w104601 (by rw [w522070 n j]; exact h.w700917 _) hu).trans
    (by linarith)

theorem w490908 (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1)
    [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → W.M.F)
    (X : w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) (X' : w131897 → ZMod (s.v115716 n C₀ (ex n (j + 1) + 1))),
    w681938 T j (s.w485201 a * s.lam) yo →
    w286200 T j (s.w485201 a * s.lam) (2 * s.v115716 n C₀ (ex n (j + 1) + 1)) yo →
    w369767 (v908891 X X') →
    let v := w831599 X' (s.w687699 r • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))
    w225675 (w962033 v) ≤ s.w485201 a * s.lam →
    ∃ yh, w698470 T j (s.w485201 a' * s.lam) yh ∧
      ∀ E, w648824 s E (w136914 X') → dist v (yh E) ≤ s.w485201 a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [w807532 n h₀, w742222 n (by omega : 1 ≤ C₀), w739528 10 r (a' + 1),
    w739528 30 (2 * r + 1) r, w739528 5 0 a', w705811, w825825 (r + (2 * r + 1) + 1)]
    with s hN w604799 w931234 w248974 w574061 anti h1 p W _ T j hj yo X X' hS hP hu v w573381
  have h := hN p
  have ht : 0 < s.t := by linarith [h.w115822]
  have hl : 0 < s.lam := h.w885716
  have hρ := (h.w886673 r).2
  have w986238 : s.w485201 (r + (2 * r + 1) + 1) ≤ s.w485201 (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.w687699 r : ℝ) * (s.w485201 (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.w485201 (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w986238 (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right w931234 hl.le]
  have e₂ : √(2 * (3 * (s.w687699 r : ℝ) * s.lam * s.t) *
      (5 * ((s.w687699 r : ℝ) * (s.w485201 (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.w485201 (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.w485201 (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.w485201 r * s.lam ^ 2 := mul_le_mul_of_nonneg_right w248974 (sq_nonneg _)
      _ = _ := by rw [hr, Sc.w485201, Sc.w485201]; ring
  have e₃ : √(s.lam ^ 2 / s.w687699 r) ≤ s.w485201 (a' + 1) * s.lam := (hr ▸ w805347 h _).le
  have fin : 5 * (s.w485201 (a' + 1) * s.lam) ≤ s.w485201 a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at w574061; nlinarith
  obtain ⟨w275999, w554119, -⟩ := w250976.1 hu
  obtain ⟨E₀, w472889, w277399⟩ := (w604799 _ X' (w588977 s n C₀ _) w554119).2 p
  obtain ⟨yh, hm, hd⟩ := v395425 h hj (h.w289578 (w222813 n j)) (h.w700917 _) (h.w058736 _)
    (h.w886673 r).1 h1 e₁ e₂ e₃ hS hP hu w472889 w277399 w573381
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem w403081 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1)
    [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ (X' : w131897 → ZMod (s.v115716 n C₀ (ex n (j + 1) + 1))) (V : w131897 → ℤ),
    w369767 X' → Indep X' V → w323743 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n C₀ (ex n (j + 1))) →
    ∃ E₀, w648824 s E₀ (w136914 X') ∧ ∀ E, w648824 s E V →
      dist (w831599 V (s.w687699 r • T.q j E₀ ⊞₂ s.w900349 • w851296 W (v156606 X' V))) (s.w900349 • T.G (j + 1) E) ≤
        s.w485201 a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [w807532 n h₀, w742222 n (by omega : 1 ≤ C₀), w861565 1 (2 * (a' + 1)),
    w825825 (a' + 1), w739528 4 0 a'] with s hN w604799 hl h1 w033666 p W _ T j hj X' V w554119 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.v115716 n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.w058736 (ex n (j + 1)), h.w998777,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have w125084 : (s.v115716 n C₀ (ex n (j + 1)) : ℝ) / s.v115716 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.v463046 (Nat.cast_pos.2 (by have := s.w361384 n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.w144903] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.v115716 n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, w823489, w000880⟩ := (w604799 _ X' (w588977 s n C₀ _) w554119).2 p
  obtain ⟨L₀, w931784, w080451⟩ := hV.2 p
  obtain ⟨E₀, w636585, hd⟩ := w803773 h (T := T) hj (h.w617991 _ (w222813 n (j + 1))) (h.w700917 _)
    (by exact_mod_cast hP) (h.w886673 _).1 (by rw [(h.w886673 _).2]; linarith) w554119 hi hm
    w125084 w823489 w000880 w931784 w080451
  refine ⟨E₀, w636585, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at w033666
  rw [w805347 h]
  nlinarith [h.w885716]

theorem w426592 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (x x' : (w131897 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : w131897 → ℤ) (Q : ℤ)
    (E' : w131897 → ZMod ((p.1 : ℕ) ^ n)),
    w762319 x → w762319 x' → Le x (w851296 W) → Le x' (w851296 W) → Loc X → Loc Y →
    w323743 s n C₀ (fun ω => X ω + Q * Y ω) →
    w369767 E' → Indep E' (fun ω => X ω + Q * Y ω) → v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.w109547 c := by
  filter_upwards [w807532 n h₀, w289787 (c + 1), w665127 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ w604799 w143549 hi w671070
  have h := hN p
  obtain ⟨L₀, w931784, w080451⟩ := w604799.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := w263080 h hx hx' le w931784 w080451 w143549 hi w671070
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (w263417 s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.w115822, h.w571296] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end w357961.w080701
