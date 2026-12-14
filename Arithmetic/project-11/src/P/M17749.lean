import P.M68960
import P.M71087
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace w403962.w525494

open NumberField Module

section FinitePlace

variable {K : Type} [Field K] [NumberField K]

private lemma w310652 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K _ r

private lemma w848691 (w : FinitePlace K) {a c : 𝓞 K} {n : ℕ} {y : 𝓞 K}
    (hy : y ∈ Ideal.span {a, c} ^ n) : w (y : K) ≤ max (w a) (w c) ^ n := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simpa using w310652 w r
  | add x y i _ _ hx hy => push_cast; exact (FinitePlace.add_le w _ _).trans (max_le hx hy)
  | mem_mul m hm i x _ hx =>
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hm
    push_cast [smul_eq_mul]
    rw [pow_succ', map_mul]
    refine mul_le_mul ?_ hx (by positivity) (by positivity)
    refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_) <;>
      simpa only [map_mul] using mul_le_of_le_one_left (by positivity) (w310652 w _)

private lemma w135958 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  rw [show (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ _, pow_mem hI' _⟩ from rfl, ClassGroup.mk0_eq_one_iff] at h
  exact h.principal

private lemma w001887 (w : FinitePlace K) {a c g : 𝓞 K} {n : ℕ}
    (hg : Ideal.span {a, c} ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  refine le_antisymm ?_ (w848691 w (hg ▸ Ideal.mem_span_singleton_self g))
  have key {y : 𝓞 K} (hy : y ∈ Ideal.span {a, c}) : w (y : K) ^ n ≤ w (g : K) := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hg ▸ Ideal.pow_mem_pow hy n)
    rw [← map_pow, show (y : K) ^ n = s * g by exact_mod_cast hs.symm, map_mul]
    exact mul_le_of_le_one_left (by positivity) (w310652 w s)
  rcases le_total (w a) (w c) with h | h
  · rw [max_eq_right h]; exact key (Ideal.subset_span (by simp))
  · rw [max_eq_left h]; exact key (Ideal.subset_span (by simp))

private lemma w450771 {R : Type*} [CommRing R] {a c : R} (hc : c ≠ 0) :
    Ideal.span {a, c} ≠ ⊥ :=
  fun h ↦ hc <| Ideal.mem_bot.mp <| h ▸ Ideal.subset_span (by simp)

private lemma w543166 {a c : 𝓞 K} (hc : c ≠ 0) :
    ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / Ideal.absNorm (Ideal.span {a, c}) := by
  obtain ⟨n, hn, g, hg⟩ := w135958 (w450771 (a := a) hc)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot, pow_eq_zero_iff hn.ne'] at hg
    exact w450771 hc hg
  have w982931 : (c : K) ≠ 0 := by exact_mod_cast hc
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero (by exact_mod_cast hg0) (pow_ne_zero _ w982931)
  have hw (w : FinitePlace K) : max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    have hwc : 0 < w (c : K) := FinitePlace.pos_iff.mpr w982931
    rw [map_div₀, ← div_self hwc.ne', max_div_div_right hwc.le, div_pow, w001887 w hg,
      map_div₀, map_pow]
  have hfin : (fun w : FinitePlace K ↦ max (w ((a : K) / c)) 1).HasFiniteMulSupport :=
    (FinitePlace.hasFiniteMulSupport hy).subset fun w h1 h ↦
      h1 <| (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').mp <| (hw w).trans h
  refine (pow_left_inj₀ (finprod_nonneg fun w ↦ by positivity) (by positivity) hn.ne').mp ?_
  rw [finprod_pow hfin, finprod_congr hw, FinitePlace.prod_eq_inv_abs_norm hy, div_pow,
    ← Nat.cast_pow, ← map_pow Ideal.absNorm, hg, Ideal.absNorm_span_singleton, div_eq_mul_inv,
    map_mul, Algebra.norm_inv, map_pow, ← Algebra.coe_norm_int, ← Algebra.coe_norm_int]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_inv, abs_pow, mul_inv, inv_inv, div_eq_mul_inv,
    mul_comm]

end FinitePlace

theorem w411532 (F : Type) [Field F] [NumberField F] (a c : 𝓞 F)
    (hc : c ≠ 0) :
    finrank ℚ F * w351061.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      w370835 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hI : (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr <| mt Ideal.absNorm_eq_zero_iff.mp (w450771 hc)
  have hN : |((Algebra.norm ℤ c : ℤ) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hmax (x : ℝ) : max x 1 ≠ 0 := (lt_max_of_lt_right one_pos).ne'
  rw [w351061.ht, mul_div_cancel₀ _ hd, show Height.logHeight₁ ((a : F) / c) =
    Real.log (Height.mulHeight₁ ((a : F) / c)) from rfl, mulHeight₁_eq,
    w543166 hc, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ ↦
      pow_ne_zero _ (hmax _)) (div_ne_zero hN hI), Real.log_div hN hI,
    Real.log_prod fun v _ ↦ pow_ne_zero _ (hmax _), w370835]
  simp only [Real.log_pow, max_comm (1 : ℝ)]
  ring

end w403962.w525494
