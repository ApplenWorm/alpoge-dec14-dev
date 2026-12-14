module

public import P.M84161

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
open w903466

structure w885911 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem w803629 : ∀ᶠ s : Sc in v620471, w885911 s := by
  filter_upwards [w028810 100, w861565 100 2, w687751 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace w885911
variable {s : Sc} (h : w885911 s)
include h
theorem w162176 : 0 < s.t := by linarith [h.t]
theorem w772309 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem w641148 : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem v207317 : 1 ≤ s.lam := by linarith [h.w641148]
theorem w885716 : 0 < s.lam := by linarith [h.w641148]
theorem w317451 (a : ℕ) : 0 < s.w485201 a := pow_pos (inv_pos.2 h.w162176) a
theorem w606793 (c : ℕ) : 0 < s.w109547 c := pow_pos (inv_pos.2 h.w885716) c
theorem w841343 {a b : ℕ} (hab : a ≤ b) : s.w485201 b ≤ s.w485201 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.w162176.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem w685472 {a b : ℕ} (hab : a ≤ b) : s.w109547 b ≤ s.w109547 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.w885716.le) (inv_le_one_of_one_le₀ h.v207317) hab
theorem w827727 (c : ℕ) : s.w109547 c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.w885716.le) (inv_le_one_of_one_le₀ h.v207317)
theorem w424891 : s.lam * s.w109547 1 = 1 := by
  rw [Sc.w109547, pow_one, mul_inv_cancel₀ h.w885716.ne']
theorem w318629 (r a : ℕ) : s.t ^ r * s.w485201 (a + r) = s.w485201 a := by
  rw [Sc.w485201, Sc.w485201, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.w162176.ne', one_pow,
    mul_one]
theorem w086418 (a : ℕ) : 100 * s.w485201 (a + 1) ≤ s.w485201 a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.w162176]; exact h.t
  rw [Sc.w485201, Sc.w485201, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.w162176) a]
theorem w644248 {a b : ℕ} (hab : a < b) : 100 * s.w485201 b ≤ s.w485201 a :=
  (mul_le_mul_of_nonneg_left (h.w841343 hab) (by norm_num)).trans (h.w086418 a)
theorem w952470 {a : ℕ} (ha : 0 < a) : 100 * s.w485201 a ≤ 1 := by
  simpa [Sc.w485201] using h.w644248 ha
theorem v049081 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.v207317 hab
theorem w165315 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.v049081 hab; rw [pow_succ'] at this; nlinarith [h.w641148, pow_pos h.w885716 a]
theorem v523752 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.v207317
theorem w720961 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.w165315 ha, h.w165315 hb, pow_pos h.w885716 m]
theorem w941266 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.w885716]
theorem w603497 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.v207317.trans h.J) (by norm_num)
theorem w643295 : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.v207317.trans h.J) two_ne_zero, sq_nonneg s.J]

end w885911

theorem w172689 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, 1 ≤ s.v929462 n C₀ := by
  filter_upwards [w163605 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem w937791 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in v620471, ∀ k ≤ m,
    400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [w537993 n h, w172689 n h, w028810 (800 + 400 * m * ((n + 4) * C₀ + 21)), w028810 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.v929462 n C₀ := by exact_mod_cast hb
  have w240261 : ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.v929462 n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) w240261
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.w637976] at hm
  nlinarith

theorem w788320 {C₀ : ℕ} {J ε : ℝ} {α : w353565 C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : w953472 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, w953472 ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem w256805 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : w369767 (v724479 q l) :=
  w063112.w692800 (w583069 hq l)
    ((w063112.w393041 hq l).trans (ZMod.card q).symm)
theorem w138557 {q : ℕ} {X : w131897 → ZMod q} (h : Loc X) : Loc (w136914 X) := h.comp fun x => (x.val : ℤ)
theorem w564940 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : |(w136914 X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem w515275 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X)
    (hi : Indep X V) : w369767 (v156606 X V) :=
  (hi.w381272 hX fun v => Equiv.addRight (v : ZMod q)).1
theorem w455801 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := by
  rw [← w063112.w514767, inv_mul_cancel]; rfl
theorem w099624 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g (w205776 g⁻¹ Z) = Z := by
  rw [← w063112.w514767, mul_inv_cancel]; rfl
theorem w774018 (q : ℕ) (m : v642603) : ∃ l, m ≠ v558972 q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem w767399 {Y : Type*} {St : ℕ → Y → Prop} {w767388 : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → w767388 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ w767388 y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, w731926⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end w357961.w080701.v887503
