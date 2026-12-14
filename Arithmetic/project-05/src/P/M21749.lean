module
public import P.M02563

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem w017558 (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (w228258 u y) = w228258 u (σ y) := by
  fin_cases u <;> simp [w228258]

theorem w203479 {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem w963940 {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem w611847 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (w887333 π u i k).v929462 ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * w228258 u (x ((π ^ j) i)) := by
  simp [w887333, v719381.v929462]

theorem w267944 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : w140551 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((w887333 π u i k).v929462 ζ x) = (w887333 π u i k).v929462 ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * w228258 u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * w228258 u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [w611847, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (w963940 _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, w017558, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem w989699 (w : w682678 L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem w058162 (w : w682678 L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem w195654 (w : w682678 L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (w058162 w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem w825369 (w : w682678 L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (w595136 : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (w700684 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have w573381 : w.valuation L ω = 1 := w989699 w w595136 hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) w573381.le)
  by_contra w713276
  have hlt := lt_of_le_of_ne hle w713276
  apply w195654 w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq w700684, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, w573381, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem v456744 {w : w682678 L} {y : L} (hy : y ≠ 0) (w573381 : w.valuation L y < 1) : 0 < v121985 w y := by
  unfold v121985
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at w573381
  omega

theorem w291550 {w : w682678 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (w573381 : w.valuation L y < 1) :
    0 < w628036 w q y := by
  unfold w628036
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (w058162 w q).mpr hq.2
  exact div_pos (by exact_mod_cast v456744 hy w573381) (by exact_mod_cast v456744 w190203 hqv)

theorem w845231 (w : w682678 L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : w628036 w q (y ^ n) = n * w628036 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold w628036 v121985
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem w120807 : w419553 := by
  intro w683842 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨w267944 u i k hζ hact, fun hq w877104 hγ hk he hfix hint w713276 => ?_⟩
  set ξ := (w887333 π u i k).v929462 ζ x with hξ
  have w022294 : ζ ^ (k : ℕ) * γ ξ = ξ := w267944 u i k hζ hact
  have w595136 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have w271428 : w.valuation L ζ = 1 := w989699 w w595136 hζ.pow_eq_one
  have w210198 : w.valuation L ξ ≤ 1 := by
    rw [hξ, w611847]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, w271428, one_pow, one_mul]
    exact hint j
  have w839213 : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have w890084 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := w825369 w hq hcop w595136 w890084 w839213
  have w849509 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ w210198
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -w022294
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, w271428, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have w829490 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have w281783 : (γ ^ e) ξ = ξ := by
    rw [hξ, w611847, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, w203479 hact.1 (w829490 e), w017558, hfix j]
  have w453135 : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have w357060 : (γ ^ n) ζ = ζ := w203479 hact.1 (w829490 n)
      have h := congrArg (γ ^ n) w022294
      rw [map_mul, map_pow, w357060] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have w815551 : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := w453135 e
    rw [w281783] at h
    exact mul_right_cancel₀ w713276 (h.trans (one_mul ξ).symm)
  have w845213 : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) w022294
    rw [mul_pow, ← pow_mul, w815551, one_mul] at h
    rw [map_pow]
    exact h
  have w350974 : ∀ h, w827422 w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    w203479 w845213 (hγ.2 h hh)
  obtain ⟨n, hn⟩ := w683842 L w q (ξ ^ e) hq w350974
  rw [w845231 w q w713276 e] at hn
  have hpos := w291550 hq w713276 w849509
  have w681963 : (0 : ℝ) < e := by exact_mod_cast he
  have w143865 : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast w143865
    omega
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ w681963]
  linarith

end w439130.w966260.w930355
