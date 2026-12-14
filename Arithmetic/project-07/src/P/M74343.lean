module
public import P.M02736
public import P.M43152
public import P.M51393

@[expose] public section

namespace w439130.V.w159965

open MvPolynomial w351061 NumberField Height

variable {k : ℕ}

theorem w465852 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w753715 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem w836579 (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (w348401 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (w221017 k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (aeval (w221017 k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (w221017 k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (w747048 k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem w128609 (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    w439130.V.w874488.w276457 (w018343 k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have w485610 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (w221017 k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [w765475, map_one, div_self w485610]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, w989959]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [w510092, aeval_X]
  have h := w836579 p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem w567212 (i : Fin (k + 2)) :
    w921053 i * ∏ j, w348401 k j = w348401 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => w044324 k j)

theorem w646400 {A : Subalgebra ℚ (w018343 k).K}
    (hx : ∀ b, (w018343 k).x b ∈ A) (hf : ∀ i, w921053 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨w921053 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(w018343 k).x j, hx j⟩ =
      φ ⟨(w018343 k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact w567212 i

theorem w362111 {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (w292498 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have w485610 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, w465852 hG, w753715]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w485610)) (Int.cast_ne_zero.2 w292498)

theorem w310316 :
    aeval (w348401 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact w337045 k

theorem w622466 (m : ℕ) : 1 ≤ w856042 m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem w018324 (w557215 : w439130.V.w874488.w794844)
    (hV : w477406) : w586998 := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have w243573 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε w243573
  obtain ⟨U, C, hU⟩ := hV (w018343 k) 1 0 (k + 2) (fun i => w921053 i)
    (fun i => w392859 i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, w941003, w860779, w439470⟩ := w557215 (w018343 k) U.A U.w548865 U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), w941003, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply w860779
    have h0 : aeval (w348401 k) G = 0 := by
      rw [hH, map_mul, w310316, zero_mul]
    exact h0
  intro a hsum hgcd ha w292498 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have w865456 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have w312585 := w362111 w941003 a (ha 0) w292498
  obtain ⟨φ, hφ⟩ := w439470 ℚ y hy0 (w128609 a (ha 0) hsum) w312585
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(w018343 k).x i, U.w548865 i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨w921053 i, U.w339672 i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := w646400 U.w548865 U.w339672 φ i
    have w153618 : ∏ j : Fin (k + 2), φ ⟨(w018343 k).x j, U.w548865 j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨w921053 i, U.w339672 i⟩ * ∏ j, y j = y i := by
      rw [← w153618, ← hφ i]
      exact hm
    have w728137 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w865456 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff w728137]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨w921053 i, U.w339672 i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have w728137 : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w865456 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero w728137)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (w856042 (∏ j, a j).natAbs : ℝ) with hR
  have hT : (w018343 k).w372658 (F := ℚ) y ≤ Real.log R := w724826 a ha
  have w221876 : 0 < R := by rw [hR]; exact_mod_cast w622466 _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((w018343 k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (w018343 k).w372658 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL w243573.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have w354342 : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos w221876]

end w439130.V.w159965

namespace w351061

theorem w227255 : w477406 → w586998 :=
  w439130.V.w159965.w018324 w439130.V.w874488.w536984

end w351061
