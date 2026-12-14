module
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w430892.w907770
open w439130.V.w618655 MvPolynomial

private theorem w903527 {σ τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : v992012 a P) : v992012 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w000244 {σ τ K : Type} [CommRing K] {s : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {t : τ → K} (h : w536890 s (t ∘ f)) : w536890 s t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := h
  refine ⟨rename f H, ?_, w903527 hf w954584, by rwa [aeval_rename]⟩
  exact fun h0 => w152520 (rename_injective f hf (by rw [h0, map_zero]))

private theorem w775949 {σ : Type} {s : ℕ} {H : MvPolynomial σ ℤ} (hH : v992012 s H)
    (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ s := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.1 hd]
    simp

private theorem w367762 {σ K : Type} [Unique σ] [CommRing K] (x : K) (H : MvPolynomial σ ℤ) :
    aeval (fun _ : σ => x) H = Polynomial.aeval x (uniqueAlgEquiv ℤ σ H) := by
  have : (aeval fun _ : σ => x) = (Polynomial.aeval x).comp (uniqueAlgEquiv ℤ σ).toAlgHom := by
    ext i
    simp [uniqueAlgEquiv_apply]
  exact congrArg (fun φ : MvPolynomial σ ℤ →ₐ[ℤ] K => φ H) this

theorem w218020 {σ K : Type} [Unique σ] [Field K] [CharZero K] {s : ℕ} {q : ℚ}
    (hq : w536890 s fun _ : σ => (q : K)) :
    ∃ m : ℤ, ((2 ^ s).factorial : ℚ) * q = m ∧ m.natAbs ≤ (2 ^ s).factorial * 2 ^ (s + 1) := by
  obtain ⟨H, w152520, w954584, w285364⟩ := hq
  set p : Polynomial ℤ := uniqueAlgEquiv ℤ σ H with hp
  have hp0 : p ≠ 0 := fun h => w152520 ((uniqueAlgEquiv ℤ σ).injective (by rw [← hp, h, map_zero]))
  have hcoeff : ∀ i, (p.coeff i).natAbs ≤ 2 ^ s := fun i => by
    rw [hp, coeff_uniqueAlgEquiv]
    exact w775949 w954584 _
  have w432456 : Polynomial.aeval q p = 0 := by
    have h1 : algebraMap ℚ K (Polynomial.aeval q p) = 0 := by
      rw [← Polynomial.aeval_algebraMap_apply, eq_ratCast, ← w367762]
      exact w285364
    exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).1 h1
  set d : ℤ := (IsFractionRing.den ℤ q : ℤ) with hd
  have w579870 : d ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have w262404 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  have w333102 : d ∣ p.leadingCoeff := den_dvd_of_is_root w432456
  have w484462 : d.natAbs ≤ 2 ^ s :=
    (Nat.le_of_dvd (Int.natAbs_pos.2 w262404) (Int.natAbs_dvd_natAbs.2 w333102)).trans (hcoeff _)
  have w641150 : d ∣ ((2 ^ s).factorial : ℤ) :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 w579870) w484462)
  obtain ⟨c, hc⟩ := w641150
  have hnd : ((IsFractionRing.num ℤ q : ℤ) : ℚ) / (d : ℚ) = q := IsFractionRing.mk'_num_den' ℤ q
  have hm : ((2 ^ s).factorial : ℚ) * q = ((c * IsFractionRing.num ℤ q : ℤ) : ℚ) := by
    have w364810 : (d : ℚ) ≠ 0 := by exact_mod_cast w579870
    have hc' : ((2 ^ s).factorial : ℚ) = (d : ℚ) * c := by exact_mod_cast hc
    have w877104 : (d : ℚ) * q = (IsFractionRing.num ℤ q : ℤ) := by
      conv_lhs => rw [← hnd]
      field_simp
    rw [hc', mul_comm (d : ℚ), mul_assoc, w877104]
    push_cast
    ring
  refine ⟨_, hm, ?_⟩
  set pr : Polynomial ℝ := p.map (Int.castRingHom ℝ) with hpr
  have w211003 : pr ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).2 hp0
  have w508103 : pr.IsRoot (q : ℝ) := by
    have h1 : Polynomial.aeval (algebraMap ℚ ℝ q) p = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, w432456, map_zero]
    rw [eq_ratCast, Polynomial.aeval_def] at h1
    rw [Polynomial.IsRoot, hpr, Polynomial.eval_map]
    convert h1
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound w211003 w508103
  have hcb : (Polynomial.cauchyBound pr : ℝ) ≤ 2 ^ s + 1 := by
    have hsup : (Finset.range pr.natDegree).sup (fun i => ‖pr.coeff i‖₊) ≤ 2 ^ s := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, hpr, Polynomial.coeff_map, eq_intCast, Real.norm_eq_abs,
        NNReal.coe_pow, NNReal.coe_ofNat, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hcoeff i
    have hlc : 1 ≤ ‖pr.leadingCoeff‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hpr,
        Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℝ).injective_int, eq_intCast,
        Real.norm_eq_abs, NNReal.coe_one, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs w262404
    have : Polynomial.cauchyBound pr ≤ 2 ^ s + 1 := by
      unfold Polynomial.cauchyBound
      gcongr
      exact (div_le_self (zero_le) hlc).trans hsup
    exact_mod_cast this
  have hqr : |(q : ℝ)| < 2 ^ s + 1 := by
    have h := NNReal.coe_lt_coe.2 hlt
    rw [coe_nnnorm, Real.norm_eq_abs] at h
    exact h.trans_le hcb
  have key : ((c * IsFractionRing.num ℤ q).natAbs : ℝ) < (2 ^ s).factorial * (2 ^ s + 1) := by
    have h2 : (((c * IsFractionRing.num ℤ q : ℤ) : ℚ) : ℝ) = (2 ^ s).factorial * (q : ℝ) := by
      rw [← hm]; push_cast; ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, h2, abs_mul, Nat.abs_cast]
    exact mul_lt_mul_of_pos_left hqr (by positivity)
  have h3 : ((2 ^ s).factorial : ℝ) * (2 ^ s + 1) ≤ (2 ^ s).factorial * 2 ^ (s + 1) := by
    have : (2 : ℝ) ^ s + 1 ≤ 2 ^ (s + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := s)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  exact_mod_cast (key.trans_le h3).le

end w387988.w430892.w907770
