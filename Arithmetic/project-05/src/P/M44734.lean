module
public import P.M72861
public import P.M00253
public import P.M26156
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w430892.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655 w607049 w607049.w782690

private theorem w658653 {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem w714913 (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem w951882 {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have w671926 : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have w672386 : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos w671926
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have w826553 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos w671926 hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul w671926.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [w826553]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (w658653 θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst w579870
  have w341139 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem w429562 {G : ℕ → ℕ} (w617340 : w811703 G (w300917 G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {w316707 : Type} [Fintype w316707]
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) (hD : w430892.w605312 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w991101 T w528699 x) (m : ℕ)
    (hm : ∀ i ∉ T, v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (hxc : ∀ l, x (w972207 l) = z l) (w272242 : x w178794 = algebraMap k F θ)
    (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (w573381 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (w528699 i)) = 0)
    (w674706 : ∀ s, w439130.w408040.v732650 ρ z (fun l => v s (w972207 l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : w967475 ω.w387973 z o v w972207 ν I₀ ≠ 0)
    (w159613 : ¬ w536890 (G (w618655.w294428 G m)) fun t : T => x t) :
    logHeight (w967475 ω.w387973 z o v w972207 ν) ≤
      1 / ((w618655.w294428 G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        w300917 G (w618655.w294428 G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.w166049 z := by
  classical
  have hr : r + 1 ≤ m := hD.w387973.w849612.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    w062531 ω hD z o w884877 ho hz T x w972207 v w674706 ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    w062531 ω hD z o w884877 ho hz T x w972207 v w674706 ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := w658653 (algebraMap k F θ)
  have w572634 := w714941 (w967475 ω.w387973 z o v w972207 ν) I₀ hI₀
    (w015344 (w379634 T x z) (w794967 T v w972207 z)) (fun J t => w379634 T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => w714913 r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at w572634
  have w700477 := w198793 ω z o w884877 ho
    (fun w : FinitePlace F => ∃ t, w (w379634 T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ w618655.w294428 G m := by
    unfold w618655.w294428
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (w618655.w742150 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have w889731 : Fintype.card (T ⊕ w349648 ι T r) ≤ w618655.w294428 G m := by
    rw [w168657 T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold w618655.w294428
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (w618655.w742150 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases w617340 (w618655.w294428 G m) T (w349648 ι T r) (w555361 T w528699 w972207 z) w889731
      (fun i => (w815262 T w528699 hm w972207 z i).mono hsize) F (w379634 T x z)
      (w794967 T v w972207 z) (w497423 T w528699 x hx w972207 z hxc v hv1 w573381) with hex | hfr
  · exact (w159613 hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := w811748 T x z w972207 w178794 hxc hcov hr
  rw [w272242] at hE
  have w745764 := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((w618655.w294428 G m : ℝ) + 1))
  have hS := w951882 hr hn hgm (algebraMap k F θ)
  linarith

end w387988.w430892.w782690
