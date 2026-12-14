import P.M29818
import P.M19154
set_option autoImplicit false

namespace w258468.w819519.C
open w803620 Set w740347.w196953.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem w124429 (h : w141995 D μ m w g) {a : K} (l : ∀ O, w927134 k O → O.valuation a * w O ≤ w' O) : w141995 D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem w586492 : w141995 D μ 0 (fun _ => 1) 1 := fun O _ π _ => w622566.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), w141995 D μ m (fun _ => 1) (g * a)) :
    w141995 D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := w549013 y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (w706332 : w015025) (f : w387038 z D)
include w706332 f

theorem w242624 {m' : ℕ} {g' : K} (h : w141995 D μ m w g) (h' : w141995 D μ m' w' g') : w141995 D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((w706332 k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem w425095 (h : w141995 D μ m w g) (n : ℕ) : w141995 D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using w586492
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using w242624 w706332 f ih h

theorem v280951 (w676138 : w846000) (w840570 : w931621) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : w141995 D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, w141995 D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := w676138 k K f.fg σ y tb
  have := w242624 w706332 f (w425095 w706332 f h (2 * Fintype.card σ)) ((w706332 k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (w707046 D y) fun O o => ((w840570 k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), w124429 this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (w414510 y O).ne', one_pow]⟩

theorem den (w499190 : w681056) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : w141995 D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), w141995 D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := w499190 k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ w124429 (w425095 w706332 f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (w414510 y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (w017923 x O), w647261 x O i]

end w258468.w819519.C
