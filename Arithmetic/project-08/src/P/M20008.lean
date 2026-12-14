module

public import P.M74803
public import P.M72467

@[expose] public section

namespace w387988

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def w581951 (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem w024143 (P : K⟦X⟧[X]) (n : ℕ) :
    (w581951 K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem w156861 (P Q : K⟦X⟧[X]) :
    w581951 K (P + Q) = w581951 K P + w581951 K Q := by
  ext n
  simp only [Polynomial.coeff_add, w024143, map_add]

private theorem w380564 (P Q : K⟦X⟧[X]) :
    w581951 K (P - Q) = w581951 K P - w581951 K Q := by
  ext n
  simp only [Polynomial.coeff_sub, w024143, map_sub]

private theorem w343986 (P Q : K⟦X⟧[X]) :
    w581951 K (P * Q) = P * w581951 K Q + Q * w581951 K P := by
  simp only [w581951, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem w377821 (a : K⟦X⟧) :
    w581951 K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [w024143, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem w715651 : w581951 K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [w024143, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem w136378 (P : K⟦X⟧[X]) :
    w581951 K (Polynomial.derivative P) =
      Polynomial.derivative (w581951 K P) := by
  ext n
  rw [w024143, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    w024143]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def w700669 (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem w350938 : Function.Injective (w700669 K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem w314037 {P : K⟦X⟧[X]} (hP : P ≠ 0) : w700669 K P ≠ 0 := by
  rw [Ne, ← map_zero (w700669 K)]
  exact fun h => hP (w350938 h)

private theorem w319107 : w700669 K Polynomial.X = RatFunc.X := by
  simp [w700669, RatFunc.algebraMap_X]

private theorem w727770 (a : K⟦X⟧) :
    w700669 K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [w700669, RatFunc.algebraMap_C]

private theorem w128271 (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    w719564 (w700669 K n / w700669 K q) =
      w700669 K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        w700669 K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := w292121 (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [w700669, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem w808821 {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (w573381 : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => w573381 j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def w316301 (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def w131138 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem w859920 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    w700669 K (Polynomial.X * w316301 p x + w131138 A B p x) /
        w700669 K (w316301 p x) =
      w685134 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, w700669 K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, w319107, w727770]
  have w713276 : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact w314037 (Polynomial.X_sub_C_ne_zero _)
  have hQ : w700669 K (w316301 p x) ≠ 0 := by
    rw [w316301, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (w713276 k)
  unfold w685134
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, w319107]
  congr 1
  have w220495 : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      w700669 K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        w700669 K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := w713276 k
    simp only [map_add, map_mul, map_pow, map_sub, w727770, w319107, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl w220495, w808821 _ _ _ fun k _ => w314037
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), w131138, w316301, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem w544244 (p : ℕ) (x : ℕ → K⟦X⟧) : (w316301 p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem w841731 (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem w492821 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (w131138 A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [w841731, hc]
  omega

private theorem w022726 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * w316301 p x + w131138 A B p x) *
        w316301 p x -
      (Polynomial.X * w316301 p x + w131138 A B p x) *
        Polynomial.derivative (w316301 p x) ≠ 0 := by
  have w295639 : (w316301 p x).Monic := w544244 p x
  have w795580 : (w316301 p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    w841731 _ x
  have htail := w492821 A B p x
  set Q := w316301 p x with hQ
  set M := w131138 A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (w295639.pow 2).coeff_natDegree
    rwa [w295639.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have w646646 : M = 0 := by
        rw [hM, w131138, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [w646646]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem w629948 (A B w029086 w456837 : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (w040182 : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (w588167 : M = w581951 K N * Q - N * w581951 K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C w029086 * N * Q ^ 2 + Polynomial.C w456837 * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) w029086) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) w456837) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (w581951 K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf w040182 w588167
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, w156861, w380564, w343986,
    w377821, w715651, w136378, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * w581951 K Q -
        w581951 K N * Polynomial.derivative Q) * hP +
      (w581951 K N * Q - N * w581951 K Q) * h2

theorem w995362 : w207111 := by
  intro K _ _ A B p x H
  have hI := w859920 A B p x
  have w307765 : w316301 p x ≠ 0 := (w544244 p x).ne_zero
  have w547309 := w022726 A B p x
  have w848249 : HahnSeries.ofPowerSeries ℤ K (w566442 A p x) =
      w566442 (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [w566442, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have w988088 : HahnSeries.ofPowerSeries ℤ K (w158316 A B p x) =
      w158316 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [w158316, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := w316301 p x
  set N := Polynomial.X * Q + w131138 A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with w040182
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := w581951 K N * Q - N * w581951 K Q with w588167
  set w029086 := w566442 A p x
  set w456837 := w158316 A B p x
  have w029106 : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have w117693 : w700669 K f =
      w767112 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, w767112, w319107, w727770]
  have w197245 : w719564 (w700669 K N / w700669 K Q) =
      w700669 K W / w700669 K Q ^ 2 := w128271 N Q w307765
  have hq := w314037 w307765
  have hw := w314037 w547309
  have hfq := w314037 w029106
  unfold w772445 at H
  rw [← hI, ← w848249, ← w988088, ← w117693, w197245, ← w727770, ← w727770] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C w029086 * N * Q ^ 2 + Polynomial.C w456837 * Q ^ 3) := by
    apply w350938
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (w700669 K) (w629948 A B w029086 w456837 N Q f W M hf w040182 w588167 w547309 hP)
  refine ⟨w700669 K M / w700669 K (f * W), ?_⟩
  have hPi := congrArg (w700669 K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : w700669 K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, w319107, w727770]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (w700669 K) 2]
    exact w314037 h2'
  rw [← hI]
  unfold w117578
  rw [← w117693, w128271 M (f * W) (mul_ne_zero w029106 w547309), ← hf']
  simp only [← w727770, ← w319107]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (w700669 K N / w700669 K Q) ^ 3 +
      w700669 K (Polynomial.C w029086) * (w700669 K N / w700669 K Q) +
        w700669 K (Polynomial.C w456837) =
      w700669 K f * w700669 K W ^ 2 / w700669 K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end w387988
