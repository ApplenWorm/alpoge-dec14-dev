import P.M65069

noncomputable section
namespace w439130.w660845
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem w385417 (u : K[X][X]) (n : ℕ) : (v409239 u).coeff n = derivative (u.coeff n) := by
  unfold v409239
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem w673528 (u v : K[X][X]) : v409239 (u + v) = v409239 u + v409239 v := by
  ext1 n; simp only [w385417, coeff_add, derivative_add]

private theorem w086892 (u : K[X][X]) : v409239 (-u) = -v409239 u := by
  ext1 n; simp only [w385417, coeff_neg, derivative_neg]

private theorem w273768 (u v : K[X][X]) : v409239 (u * v) = v409239 u * v + u * v409239 v := by
  ext1 n
  simp only [w385417, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem w764091 (f : K[X]) : v409239 (C f) = C (derivative f) := by
  ext1 n; rw [w385417, coeff_C, coeff_C]; split_ifs <;> simp

private theorem w352393 (G u v : K[X][X]) : v597811 G (u + v) = v597811 G u + v597811 G v := by
  simp only [v597811, w673528, derivative_add]; ring

private theorem w474470 (G u v : K[X][X]) : v597811 G (u - v) = v597811 G u - v597811 G v := by
  simp only [v597811, sub_eq_add_neg, w673528, w086892, derivative_add, derivative_neg]; ring

private theorem w832045 (G : K[X][X]) : v597811 G 0 = 0 := by
  have h := w352393 G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem w459749 (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    v597811 G (∑ i ∈ s, f i) = ∑ i ∈ s, v597811 G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, w832045]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, w352393, ih]

private theorem w309191 (G u v : K[X][X]) : v597811 G (u * v) = v597811 G u * v + u * v597811 G v := by
  simp only [v597811, w273768, derivative_mul]; ring

private theorem w643722 (G : K[X][X]) : v597811 G G = 0 := by
  simp only [v597811]; ring

private theorem w375496 (G : K[X][X]) (f : K[X]) : v597811 G (C f) = derivative G * C (derivative f) := by
  simp only [v597811, w764091, derivative_C, mul_zero, sub_zero]

private theorem w216653 (G u : K[X][X]) (k : ℕ) :
    v597811 G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * v597811 G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, w309191, ih]; push_cast; ring

private theorem w460506 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : v597811 G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, w216653, h0, zero_mul, zero_mul]

private theorem w994153 (G w : K[X][X]) (h : G ∣ w) : G ∣ v597811 G w := by
  obtain ⟨v, rfl⟩ := h
  rw [w309191, w643722, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem w857182 (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    v597811 G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [w309191, w375496, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, w460506 p]
  ring

end Derivation

private theorem w977233 {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem w943264 {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (w295639 : G.Monic) (w795580 : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let w639849 : F[X] := G.map φ
  have w081121 : w639849.Monic := w295639.map φ
  have w949454 : w639849.natDegree = N := by rw [w295639.natDegree_map]; exact w795580
  have w786839 : Irreducible w639849 := (w295639.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible w639849) := ⟨w786839⟩
  have w817815 : w639849 ≠ 0 := w081121.ne_zero
  let L := AdjoinRoot w639849
  let ι : K[X][X] →+* L := (AdjoinRoot.mk w639849).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk w639849 (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ w295639
  have w598882 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk w639849 ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have w559358 : ι X = AdjoinRoot.root w639849 := by
    change AdjoinRoot.mk w639849 ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have w197245 : derivative w639849 ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : w639849.Separable := (separable_iff_derivative_ne_zero w786839).2 w197245
  let s : L := AdjoinRoot.root w639849
  have w159613 : minpoly F s = w639849 :=
    (minpoly.eq_of_irreducible_of_monic w786839 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) w081121).symm
  have w249697 : IsSeparable F s := by unfold IsSeparable; rw [w159613]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L w249697 p]
    exact IntermediateField.adjoin_root_eq_top w639849
  let pb := AdjoinRoot.powerBasis w817815
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, w949454]
  have w992307 : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have w934649 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank w992307, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [w934649] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have w473492 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, w598882, w559358, Algebra.smul_def, pow_mul]
  have w477261 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [w473492]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := w477261 (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, w598882, hf, sub_self]
  · intro f hf i hi
    rw [← hι, w473492] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have w713276 : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := w477261 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, w598882, ← hf, mul_left_comm, mul_inv_cancel₀ w713276, mul_one, sub_self]

theorem w119734 : w792882 := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' w157548
  have hpp : p.Prime := Fact.out
  have w595136 : 0 < N := by have := hA.N2; omega
  have w291740 : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 30 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 30 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N w595136)
        _ = 30 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd w595136 hdvd) (by omega)
  have w048693 : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have w268925 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.w403806
  obtain ⟨w477261, hind, hinv⟩ := w943264 p N G hA.monic hA.deg hA.w403806 w595136 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have w578897 : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : v597811 G u = S ^ p * R' ^ k * (R' * v597811 G R - R * v597811 G R') := by
    rw [hu, w578897, w309191, w460506 p, w309191, w216653]
    linear_combination (R * R' ^ k * v597811 G R' * S ^ p) * hcast
  have w593734 : G ∣ v597811 G u - derivative G * w504903 p * C n ^ p := by
    have e : v597811 G u - derivative G * w504903 p * C n ^ p =
        S ^ p * R' ^ k * (R' * v597811 G R - R * v597811 G R' - derivative G * w504903 p * R' ^ 2) +
          derivative G * w504903 p * ((R' * S) ^ p - C n ^ p) := by
      have w683248 : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, w683248]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right w157548 _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := w477261 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have w362322 : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have w058641 : G ∣ C (h ^ p) * v597811 G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have w222260 : v597811 G (C (h ^ p)) = 0 := by rw [map_pow]; exact w460506 p G _
    have := w994153 G _ w362322
    rwa [w474470, w309191, w459749, w222260, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => w857182 p G (f' i) i)] at this
  have w572701 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (v597811 G u - derivative G * w504903 p * C n ^ p) -
          (C (h ^ p) * v597811 G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [w504903, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right w593734 _) w058641
  have w954404 := (w268925.dvd_or_dvd w572701).resolve_left w048693
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ w954404) 0 w595136
  simp only [e, ↓reduceIte] at h0
  have w918091 : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact w977233 p (h * n) (mul_ne_zero hh hn) (f' 0) w918091

end w439130.w660845
