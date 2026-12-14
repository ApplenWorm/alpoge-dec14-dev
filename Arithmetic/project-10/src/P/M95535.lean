module
public import P.M37473
import P.M92858
import P.M74619
import P.M13212
public import P.M50171
public import P.M49742
public import P.M65723
public import P.M29148
public import P.M88908

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466 w181844
private theorem w011810 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem w522070 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem w222813 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem w588977 (s : Sc) (n C₀ k : ℕ) : s.v929462 n C₀ ≤ s.v115716 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem w805347 {s : Sc} {n C₀ p : ℕ} (h : w439130.w181769.v037641 s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (w439130.w181769.w687699 s) (2 * a)) = (w439130.w181769.w485201 s) a * s.lam := by
  have ht : 0 < (w439130.w181769.v594492 s) := by linarith [h.w115822]
  have := h.w885716
  rw [(h.w886673 _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold w439130.w181769.w485201; positivity), w439130.w181769.w485201, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w439130.w181769.w592151
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam (w439130.w181769.v066965 s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → W.M.F), w681938 T j δ yo →
    w949109 T s j δ (s.v115716 n C₀ (ex n j)) yo → w286200 T j (10 * δ + 1) (2 * s.v115716 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [w439130.w181769.w807532 n h₀,
    w439130.w181769.w742222 n (by omega : 1 ≤ C₀)] with s num w104601 p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.w289578 (w222813 n j)
  have w011594 := fun (Y : w131897 → ZMod (s.v115716 n C₀ (ex n j))) hY =>
    (w104601 _ Y (by rw [w522070 n j]; exact w588977 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, w087680, -⟩ := w264918 (ZMod (s.v115716 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', w143549, w833858⟩ := w264918 (ZMod (s.v115716 n C₀ (ex n j + 1))) w087680.1
    exact dist_nonneg.trans (hS.up E' E (w291054 w143549 w087680 w833858))
  refine ⟨fun X V hX hi hV => (w439130.w181769.w570740 h hj hq hS hP w011594 ?_ hX hi hV).trans (by linarith),
    fun X E hu => (w439130.w181769.w864302 h hj hq hS hP w011594 ?_ hu).trans (by linarith)⟩
  · exact h.v463046 (by exact_mod_cast NeZero.pos _) (by rw [w011810 hj]; exact h.ratio _)
  · rw [w522070 n j]
    exact_mod_cast h.w700917 _
theorem _root_.w439130.w181769.w490908 (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : 6 * a' + 9 ≤ w439130.w181769.v080436.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)) (j : ℕ), j < n → ∀ (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → W.M.F)
    (X : w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) (X' : w131897 → ZMod (s.v115716 n C₀ (ex n (j + 1) + 1))),
    w681938 T j ((w439130.w181769.w485201 s) a * s.lam) yo → w286200 T j ((w439130.w181769.w485201 s) a * s.lam) (2 * s.v115716 n C₀ (ex n (j + 1) + 1)) yo →
    w369767 (v908891 X X') →
    let v := w831599 X' ((w439130.w181769.w687699 s) r • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))
    w225675 (w962033 v) ≤ (w439130.w181769.w485201 s) a * s.lam →
    ∃ yh, w698470 T j ((w439130.w181769.w485201 s) a' * s.lam) yh ∧ ∀ E, w648824 s E (w136914 X') → dist v (yh E) ≤ (w439130.w181769.w485201 s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [w439130.w181769.w807532 n h₀,
    w439130.w181769.w742222 n (by omega : 1 ≤ C₀),
    w439130.w181769.w825825 (r + (2 * r + 1) + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811,
    w439130.w181769.w739528 10 r (a' + 1) (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w739528 30 (2 * r + 1) r (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w739528 5 0 a' (w439130.w181769.w056155 (by norm_num))]
    with s num w104601 one ⟨pos, anti, _⟩ lin w098123 last p W _ T j hj yo X X' hS hP hu v w573381
  clear w191378
  have h := num p
  have hl := h.w885716
  have ht : 0 < (w439130.w181769.v594492 s) := by linarith [h.w115822]
  obtain ⟨E₀, w472889, w277399⟩ := (w104601 _ X' (w588977 s n C₀ _) (w250976.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.w886673 r
  have e₁ : 10 * ((w439130.w181769.w687699 s) r * ((w439130.w181769.w485201 s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (w439130.w181769.w485201 s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (w439130.w181769.v594492 s) ^ r * (w439130.w181769.w485201 s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (w439130.w181769.v594492 s) ^ r * (w439130.w181769.w485201 s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (w439130.w181769.w687699 s) r * s.lam * (w439130.w181769.v594492 s)) * (5 * ((w439130.w181769.w687699 s) r * ((w439130.w181769.w485201 s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (w439130.w181769.w485201 s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (w439130.w181769.v594492 s) ^ (2 * r + 1) * (w439130.w181769.w485201 s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (w439130.w181769.w485201 s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, w439130.w181769.w485201, w439130.w181769.w485201]; ring
  obtain ⟨yh, hM, hd⟩ := w439130.w181769.w718782 h hj (h.w289578 (w222813 n j)) (h.w700917 _) (h.w058736 _) ρ₁ one e₁ e₂
    (w805347 h (a' + 1)).le hS hP hu w472889 w277399 w573381
  have fin : 5 * ((w439130.w181769.w485201 s) (a' + 1) * s.lam) ≤ (w439130.w181769.w485201 s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.w439130.w181769.w403081 (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : 2 * a' + 3 ≤ w439130.w181769.v080436.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)) (j : ℕ), j < n → ∀ (X' : w131897 → ZMod (s.v115716 n C₀ (ex n (j + 1) + 1))) (V : w131897 → ℤ),
    w369767 X' → Indep X' V → w323743 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n C₀ (ex n (j + 1))) →
    ∃ E₀, w648824 s E₀ (w136914 X') ∧ ∀ E, w648824 s E V →
      dist (w831599 V ((w439130.w181769.w687699 s) r • T.q j E₀ ⊞₂ s.w900349 • w851296 W (v156606 X' V))) (s.w900349 • T.G (j + 1) E) ≤ (w439130.w181769.w485201 s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [w439130.w181769.w807532 n h₀,
    w439130.w181769.w742222 n (by omega : 1 ≤ C₀),
    w439130.w181769.w825825 (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w739528 4 0 a' (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 1 (2 * (a' + 1)) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s num w104601 one last hρ p W _ T j hj X' V hX hi hV hm
  clear w191378
  have h := num p
  obtain ⟨X₀, w823489, w000880⟩ := (w104601 _ X' (w588977 s n C₀ _) hX).2 p
  obtain ⟨L₀, w931784, w080451⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.w886673 (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.v115716 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.w058736 (ex n (j + 1)), h.w998777] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.v115716 n C₀ (ex n (j + 1) + 1))
  have w125084 : (s.v115716 n C₀ (ex n (j + 1)) : ℝ) / s.v115716 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.v463046 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.w144903]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.v115716 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, w636585, hd⟩ := w439130.w181769.w373125 h (T := T) hj (h.w617991 _ (w222813 n (j + 1))) (h.w700917 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm w125084 w823489 w000880 w931784 w080451
  refine ⟨E₀, w636585, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.w885716.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [w805347 h]
  linarith
theorem _root_.w439130.w181769.w426592 (c : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (x x' : (w131897 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : w131897 → ℤ) (Q : ℤ) (E' : w131897 → ZMod ((p.1 : ℕ) ^ n)),
    w762319 x → w762319 x' → Le x (w851296 W) → Le x' (w851296 W) → Loc X → Loc Y → w323743 s n C₀ (fun ω => X ω + Q * Y ω) →
    w369767 E' → Indep E' (fun ω => X ω + Q * Y ω) → v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.w109547 c := by
  filter_upwards [w439130.w181769.w807532 n h₀,
    w439130.w181769.w289787 (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w665127 8 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ w104601 w143549 hi w671070
  clear w297025
  obtain ⟨L₀, w931784, w080451⟩ := w104601.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := w439130.w181769.w573522 (num p) hx hx' le w931784 w080451 w143549 hi w671070
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (w263417 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end w357961.w080701
