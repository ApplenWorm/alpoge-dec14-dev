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
  filter_upwards [w028810 100, w861565 100 2, w580555] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace w885911
variable {s : Sc} (h : w885911 s)
include h
theorem w162176 : 0 < s.t := by linarith [h.t]
theorem w772309 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem w641148 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.w772309]
theorem v207317 : 1 ≤ s.lam := by linarith [h.w641148]
theorem w885716 : 0 < s.lam := by linarith [h.w641148]
theorem w317451 (a : ℕ) : 0 < s.w485201 a := pow_pos (inv_pos.2 h.w162176) a
theorem w606793 (c : ℕ) : 0 < s.w109547 c := pow_pos (inv_pos.2 h.w885716) c
theorem w841343 {a b : ℕ} (hab : a ≤ b) : s.w485201 b ≤ s.w485201 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.w162176).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem w685472 {a b : ℕ} (hab : a ≤ b) : s.w109547 b ≤ s.w109547 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.w885716).le (inv_le_one_of_one_le₀ h.v207317) hab
theorem w827727 (c : ℕ) : s.w109547 c ≤ 1 := h.w685472 (Nat.zero_le c)
theorem w424891 : s.lam * s.w109547 1 = 1 := by rw [Sc.w109547, pow_one, mul_inv_cancel₀ h.w885716.ne']
theorem w318629 (r a : ℕ) : s.t ^ r * s.w485201 (a + r) = s.w485201 a := by
  rw [Sc.w485201, Sc.w485201, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.w162176.ne', one_pow, mul_one]
theorem w086418 (a : ℕ) : 100 * s.w485201 (a + 1) ≤ s.w485201 a := by
  rw [← h.w318629 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.w317451 _).le
theorem w644248 {a b : ℕ} (hab : a < b) : 100 * s.w485201 b ≤ s.w485201 a :=
  le_trans (mul_le_mul_of_nonneg_left (h.w841343 hab) (by norm_num)) (h.w086418 a)
theorem w952470 {a : ℕ} (ha : 0 < a) : 100 * s.w485201 a ≤ 1 := h.w644248 ha
theorem v049081 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.v207317 hab
theorem w165315 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.w641148 (pow_pos h.w885716 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.v049081 hab
theorem v523752 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.v207317
theorem w720961 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.w165315 ha, h.w165315 hb, h.v523752 m]
theorem w941266 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.w885716]
theorem w603497 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.v207317.trans h.J) three_ne_zero
theorem w643295 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.v207317]
end w885911

theorem w937791 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in v620471, ∀ k ≤ m,
    400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [w537993 n h, w028810 (400 * ((m + 1) * ((n + 4) * C₀ + 21))), w028810 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.v929462 n C₀ := by
    have := Real.log_le_self (x := s.v929462 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.w637976 at this
    linarith
  have w462571 : (1 : ℝ) ≤ s.v929462 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ ^ (m + 1) :=
    calc ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ * s.v929462 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.v929462 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.w637976 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.w637976
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem w172689 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, 1 ≤ s.v929462 n C₀ := by
  filter_upwards [w537993 n h, w028810 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.w637976, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem w788320 {C₀ : ℕ} {J ε : ℝ} {α : w353565 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : w953472 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, w953472 ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem w256805 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : w369767 (v724479 q l) :=
  (w750216 hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (w546029 (Equiv.funUnique Unit _))
theorem w138557 {q : ℕ} {X : w131897 → ZMod q} (h : Loc X) : Loc (w136914 X) := h.comp fun x => (x.val : ℤ)
theorem w564940 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : |(w136914 X ω : ℝ)| ≤ q := by
  rw [w136914, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem w515275 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V) : w369767 (v156606 X V) :=
  (Indep.w381272 hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem w455801 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem w099624 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g (w205776 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem w774018 (q : ℕ) (m : v642603) : ∃ l, m ≠ v558972 q l :=
  (w112164 q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem w767399 {Y : Type*} {St : ℕ → Y → Prop} {w767388 : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → w767388 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ w767388 y := by
  by_contra none
  have w517091 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, w451763⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := w517091 M le_rfl
  linarith [hN y]

end w357961.w080701.v887503
