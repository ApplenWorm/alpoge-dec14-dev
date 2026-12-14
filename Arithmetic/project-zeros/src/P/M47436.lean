module

public import P.M06834
public import P.M02149
public import P.M06095
public import P.M50673
public import P.M09312

@[expose] public section

noncomputable section

namespace w920300.w403676.Loc.w139252

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial
open scoped ENNReal

variable {A : v746865}

theorem w146220 (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open v747052 v747052.Sub v460876 Poly in
theorem w487153 (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (w165934 (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (w165934 p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.w122697.1 hX
  rw [Sub.w122697]
  have hC : ∀ c : ℤ, L ≤ L.v663963 (w165934 (C c) b b) := fun c => Sub.w122697.1 (by
    rw [w849431]
    exact (Sub.w605169 c 1 L).trans (Sub.v117787 L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : w165934 (p + q) b b = w165934 p b b + w165934 q b b := by
      ext r i
      simp [w165934, add_mul]
    rw [e, Sub.v186788]
    intro x hx
    rw [Sub.v205885, w228837]
    exact add_mem (Sub.v205885.1 (Sub.v186788.1 hp hx)) (Sub.v205885.1 (Sub.v186788.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, w508642, Sub.v186788]
    intro x hx
    rw [Sub.v205885, w963817]
    exact Sub.v205885.1 (Sub.v186788.1 h (Sub.v205885.1 (Sub.v186788.1 hX' hx)))

open v747052 v747052.Sub v460876 in
theorem w470779 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (w513829 : (J.map (w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 (p * q) b b)) =
      (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 p b b)) +
        (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 q b b)) := by
  have hX : (A.w199037 ℓ J).map (w165934 (Polynomial.X : ℤ[X]) b b) ≤ A.w199037 ℓ J :=
    (A.w536965 ℓ _ J).trans ((A.w199037 ℓ).mono w513829)
  have w274997 : A.w199037 ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.w087250 ℓ J).1.1
  have hinj : Function.Injective (w165934 p b b).mulVec :=
    w357961.w257410.w758931 (by rw [w145764]; exact pow_ne_zero _ hp)
  rw [w508642, ← Sub.v708928,
    (A.pl ℓ).T.rel_add (Sub.v146988 _ (w487153 ℓ hX q)) (w487153 ℓ hX p),
    w357961.w257410.w968431 A ℓ hinj w274997 ((A.pl ℓ).T.w944867 _ _ w274997)]

open v460876 in
theorem w885915 (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * w322504.w553964 J) := by
  obtain ⟨hpure, hrk⟩ := A.w087250 ℓ J
  rw [w849431, A.w282760 ℓ _ hpure.1 c hc, hpure.w530617 (Nat.cast_nonneg _), hrk]

theorem w435838 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (w513829 : (J.map (w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * w322504.w553964 J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 p b b))
    with w536454
  set v : ℕ := padicValInt ℓ (f.coeff 0) with w895335
  set a : ℝ≥0∞ := ENNReal.ofReal (v * w322504.w553964 J) with w112074
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have w177481 : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc w144612
    simp only [w536454]
    rw [w885915 ℓ J hc, w144612, w112074, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have w963259 : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [w536454, v460876.w217442 h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    w470779 ℓ w513829 hp q
  have w974735 : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp w710571
    obtain ⟨r, hr⟩ := Poly.w607297 p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := w963259 _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, w177481 _ (b * n) (pow_ne_zero _ hp) (by rw [w146220 ℓ _, w710571]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have w029106 : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have w462571 : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := w963259 _ _ fun i _ => by simp
      rw [h0, w177481 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (w029106 k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k w051119 _
    obtain ⟨q, w190203, hq⟩ := Poly.w934572 f w051119
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have w363424 : q.coeff 0 ≠ 0 := by rw [w190203]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := w963259 _ _ hq
    rw [w462571, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      w177481 _ (k + 1 - b) hc (by rw [w146220 ℓ _])] at h1
    have h2 := w974735 q (b - 1) w363424 (by rw [w190203, w146220 ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have w688553 : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have w694113 : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← w694113]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← w694113]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set w189078 : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have w163632 : 0 < w189078 := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have w337904 : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ w189078 := by
    intro k hk
    obtain ⟨h1, h2⟩ := w688553 k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra w713276
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 w713276)
  obtain ⟨k, hk⟩ := exists_nat_gt (w189078 / |t - α| + K)
  have w578897 : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ w189078 / |t - α| := div_nonneg w163632.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := w337904 k w578897
  have : w189078 < k * |t - α| := by
    have h3 : w189078 / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end w920300.w403676.Loc.w139252
