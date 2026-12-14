module
public import P.M84910
public import P.M96869

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def w113696 (Ps : Finset Nat.Primes) (X : ∀ α, w131897 → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    v746865.v001272 w.A :=
  w584145 Ps fun P => w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) (s P)

theorem w490519 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)}
    (hX : w369767 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (w282358 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ w282358 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    w606687 (w113696 w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (w282358 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold w113696
  refine w227355 _ _ fun P hP => ?_
  have h1 := w305898 w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).w128974] at h1
  have h2 : w225675 (w392675 w.A.tow058570 (fun α => w497955 P (Ω α) (v α) (X α)) (s P)).w219048 ≤
      |w282358 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | w713276
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := w713276
    have hM : 0 ≤ w282358 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem w422803 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)}
    (hX : w369767 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (w282358 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ w282358 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (w682388 : τ ≤ 1 / 4) (hnorm : ∀ α, w225675 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (v156606 (X α) (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S α (X α) ⊞₂ w851296 w.A.tow058570 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ w530770 (S α (X α)) (w851296 w.A.tow058570 Z))
    (w346592 : ∀ α, w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ≤ κ₂) :
    w228578 (w113696 w (Ω := Ω) (v := v) Ps X s) (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)) -
        2 * w228578 (w113696 w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        w282358 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * w176568 (2 * τ) T))) +
        2 * w225675 (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)).w219048) := by
  classical
  unfold w228578 w113696
  rw [w137198, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [w768452 _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / w282358 P with w709570
  have hst : s P = w282358 P • t := by
    funext α
    simp only [w709570, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (w282358 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have w038255 : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have w974735 := w208871 w hq S hS hS0 hX P (s P) t (w282358 P) hst w038255 r hr (hT P hP) (hτ P hP) w682388 hnorm
    (hshift P hP) hpos w346592
  have w800715 := w226521 w hq hX P (s P) (r : ℝ≥0)
  have w463900 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at w974735
  have h1 := mul_le_mul_of_nonneg_left w974735 w463900
  have h2 := mul_le_mul_of_nonneg_left w800715 w463900
  nlinarith [h1, h2]

end w883580
