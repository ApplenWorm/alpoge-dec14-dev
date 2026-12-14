import P.M66992

section

noncomputable section
namespace w403962.w820376.w262670
open NumberField IsDedekindDomain

namespace w818976

variable {L : Type} [Field L] [NumberField L]

theorem w017558 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (w759676.w228258 u y) =
    w759676.w228258 u (γ y) := by
  fin_cases u <;> simp [w759676.w228258]

omit [NumberField L] in
theorem w814299 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d)
    (k : Fin d.factorial) :
    (w759676.w887333 π u i k).v929462 ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * w759676.w228258 u (x ((π ^ j) i)) :=
          by
  simp [w759676.v719381.v929462, w759676.w887333]

theorem w240816 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d))
        (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h

theorem w991115 {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : w759676.w140551 ζ x
        γ π) :
    ζ ^ (k : ℕ) * γ ((w759676.w887333 π u i k).v929462 ζ x) = (w759676.w887333 π u i
        k).v929462 ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * w759676.w228258 u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * w759676.w228258 u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, w017558, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ'
      (fun j => ζ ^ (j * (k : ℕ)) * w759676.w228258 u (x ((π ^ j) i)))
      d.factorial
  have h2 := Finset.sum_range_succ
      (fun j => ζ ^ (j * (k : ℕ)) * w759676.w228258 u (x ((π ^ j) i)))
      d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * w759676.w228258 u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * w759676.w228258 u (x ((π ^ 0) i)) := by
    rw [w240816, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [w814299, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)

theorem w755259 (w : w759676.w897378 L) {ξ : L} {n : ℕ} (hn : 0 < n) (h
    : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w578776 {w : w759676.w897378 L} {q n : ℕ} (hw : w759676.v367619 w
    q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)

theorem w825369 {w : w759676.w897378 L} {q n : ℕ} (hw : w759676.v367619 w
    q) (hn : ¬ q ∣ n) {ξ : L}
    (w270489 : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have w143865 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have w512697 := w755259 w w143865 w270489
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) w512697)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have w462571 : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' w512697 j)) hlt
  have w969259 : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, w270489, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, w969259]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => w462571 j
  rw [w578776 hw hn] at hlt'
  exact lt_irrefl _ hlt'

theorem w891179 {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y)
    (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)

theorem w840936 (w : w759676.w897378 L) {y : L} (hy : y ≠ 0) (h : w.valuation L y <
    1) :
    0 < w759676.w481559 w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold w759676.w481559
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

theorem w474039 (w683842 : w364144.w268216) [IsGalois ℚ L] {d : ℕ} (ζ :
    L) (x : Fin d → L)
    (w : w759676.w897378 L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : w759676.w140551 ζ x γ π) (hw : w759676.v367619 w q)
        (w877104 : d < q)
    (hgen : w759676.w081247 w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (w721131 : ∀ j : ℕ, w.valuation L (w759676.w228258 u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (w759676.w887333 π u i k).v929462 ζ x ≠ 0) :
    1 / (e : ℝ) ≤ w759676.w397832 w q ((w759676.w887333 π u i k).v929462 ζ x) := by
  set B := (w759676.w887333 π u i k).v929462 ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := w991115 ζ x γ π u i k hζ hγ
  have w854262 : ¬ q ∣ d.factorial := fun h =>
      absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 w877104)
  have hζ1 : w.valuation L ζ ≤ 1 := w755259 w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, w814299]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (w721131 j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have w270489 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := w825369 hw w854262 w270489 hξ
  have hlt : w.valuation L B < 1 := by
    have w759487 : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) w759487
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have w664954 : (γ ^ e) ζ = ζ := w891179 hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, w814299, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, w664954, w017558, hfix j]
  have w462571 : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) =
            ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := w462571 e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have w122681 : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := w683842 L w q (B ^ e) hw fun h hh => w891179 w122681 (hgen.2 h hh)
  have w330382 : w759676.w397832 w q (B ^ e) = e * w759676.w397832 w q B := by
    unfold w759676.w397832 w759676.w481559
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul,
        Int.cast_natCast]
    ring
  have w105727 : 0 < w759676.w397832 w q B := by
    have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have w094685 : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (w840936 w hB0 hlt))
      (Int.cast_pos.2 (w840936 w w190203 w094685))
  have w681963 : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, w330382]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ w681963]
  linarith [hn, w330382]

end w818976

open w818976

theorem w120807 : w759676.w419553 := by
  intro w683842 L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨w991115 ζ x γ π u i k hζ hγ, fun hw w877104 hgen hk he hfix w721131 hB0 =>
    w474039 w683842 ζ x w q γ π u i k e hζ hγ hw w877104 hgen hk he hfix w721131 hB0⟩

end w403962.w820376.w262670
