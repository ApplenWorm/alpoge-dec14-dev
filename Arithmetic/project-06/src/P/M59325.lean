module
public import P.M41175
public import P.M40626
public import P.M84941
public import P.M50171
public import P.M64430
public import P.M85479

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v155653
variable [w439130.w181769.v080436]
open w903466 w936444
variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}
structure _root_.w439130.w181769.v493898 (d : v622112 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (w439130.w181769.v594492 s) ≤ r * s.w456816 16
  high : (r : ℝ) * s.w456816 16 ≤ R + 3 * s.lam * (w439130.w181769.v594492 s) + s.w109547 16
  fin : A.w152852 z₀
  w484530 : w322661 z₀ (s.w456816 16) (r * s.w456816 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.v463997| ≤ 2 * s.w109547 16
  w305471 : dist z₀ (y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • G) ≤ 3 * s.w109547 16
  red : w953472 (s.w109547 16) fun p : w353565 C₀ s.J =>
    dist (A.w420401 p.1 z₀) (A.w420401 p.1 y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • A.w420401 p.1 G) ≤ 3 * s.w109547 16
theorem _root_.w439130.w181769.w320457 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : c + 2 ≤ w439130.w181769.v080436.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((w439130.w181769.v594492 s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, w439130.w181769.v493898 d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', w382823, box⟩ := w439130.w181769.w508889 hA h₀ 16 (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    w439130.w181769.w028810 5 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 2 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 2 (c + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s box ht hl w931845 w513829 hJ₁ anti y G R D hy hG hR hD
  clear w297025 w382823
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := w439130.w181769.w521046 (zero_le_one.trans l₁) (by linarith)
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have w072758 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) * ((w439130.w181769.v594492 s) + 1) ≤ 2 * s.lam * ((w439130.w181769.v594492 s) + 1) := by gcongr
  have w778835 : 2 * s.lam * ((w439130.w181769.v594492 s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((w439130.w181769.v594492 s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, w305471, red⟩ := box y _ R _ D _ hy (hG.smul hA (w999028 (w439130.w181769.v066965 s) s.lam)) (hR.trans (w857491 (by norm_num)))
    (range.trans (w778835.trans (w857491 (by norm_num)))) (hD.trans w072758) (height.trans (w513829.trans w072758))
  have pos : 0 < s.w109547 16 := anti.2.2.1 16
  have one : s.w109547 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.w046131 hy
  have top : 0 ≤ R + 3 * s.lam * (w439130.w181769.v594492 s) := by positivity
  set r := ⌈(R + 3 * s.lam * (w439130.w181769.v594492 s)) / s.w109547 16⌉₊
  have low : R + 3 * s.lam * (w439130.w181769.v594492 s) ≤ r * s.w109547 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.w109547 16 ≤ R + 3 * s.lam * (w439130.w181769.v594492 s) + s.w109547 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, w484530, ht', w833574, mean⟩ := hw.v189190 hA pos (R' := r * s.w109547 16) (by nlinarith)
  rw [← w314219 (zero_le_one.trans l₁)] at low w484530
  refine ⟨r, z₀, low, (w314219 (zero_le_one.trans l₁) 16).symm ▸ high, fin, w484530, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [w857491 (show c + 1 ≤ c + C' + 1 by omega), w857491 (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • G)]
  · rw [v746865.w817772] at hp
    linarith [dist_triangle (A.w420401 p.1 z₀) (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • A.w420401 p.1 G),
      w586893 p.1 z₀ w]
theorem _root_.w439130.w181769.w823862 (hA : w339979 d C) (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.w253057 C₀ + 1) → w328301) (σ : Fin (2 * r) → Fin (s.w253057 C₀ + 1)), A.w152852 z₀ →
    w322661 z₀ (s.w456816 16) (r * s.w456816 16) → (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (w748927 ℚ ∘ σ) →
    A.w152852 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    w953472 (s.w109547 21) fun p : w353565 C₀ s.J => Function.Injective (w748927 (w637941 p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : w637941 p.1) ≠ w748927 _ (σ v)) →
      dist (A.w420401 p.1 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ x))
        (w784210 (A.res p.1).mass (w748927 _) (s.w456816 16) r (fun i => g i • A.w420401 p.1 z₀) σ x) ≤ s.w109547 21 := by
  filter_upwards [w439130.w181769.w396236 hA h₀ 21 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w901658 h₀,
    w439130.w181769.w194841 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 (4 * C) (w439130.w181769.w199443 C),
    w439130.w181769.w687751 1 16 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s fib sizes hl hC w513829 hJ₁ anti r z₀ g σ fin w484530 hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w314219 l₀.le]; exact anti.2.2.1 16
  have one : (s.w456816 16 : ℝ) ≤ 1 := by rw [w314219 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨w861866, ht⟩ := w321313 g hA pos fin w484530 h
  refine ⟨w861866, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.w456816 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := w321064 g (σ := σ) hA pos fin w484530
  obtain ⟨E, hE, hH, hg⟩ := w049009 h h₁
  have w492462 : E.w492462 = 2 * r := by simp [hE, w904492.v999155.w492462, w609962]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.w456816 16 : ℝ) * s.lam ^ 16 = 1 := by rw [w314219 l₀.le]; exact w625936 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (w940015 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [w492462, pow_succ']
    push_cast
    gcongr
  · rw [w492462, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end w357961.w080701.v155653
