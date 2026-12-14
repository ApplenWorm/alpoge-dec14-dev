module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

namespace w387988

open Polynomial

section Helpers

variable {L : Type*} [CommRing L] (μ : MulRingNorm L)

private lemma w490990 (hna : IsNonarchimedean μ) {ι : Type*} (s : Finset ι)
    (f : ι → L) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, μ (f i) < c) : μ (∑ i ∈ s, f i) < c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hna _ _).trans_lt (max_lt (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

private lemma w928385 (hna : IsNonarchimedean μ) {ι : Type*} (s : Finset ι)
    (f : ι → L) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, μ (f i) ≤ c) : μ (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hna _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

private lemma w121392 (hna : IsNonarchimedean μ) {p : ℕ} (hp : p.Prime)
    (w718895 : μ (p : L) < 1) (w083233 : ∀ n : ℕ, μ (n : L) ≤ 1) {w : L} (hw : μ w ≤ 1)
    (h : μ (w ^ p - 1) < 1) : μ (w - 1) < 1 := by
  set S : L := ∑ k ∈ Finset.Ioo 0 p, w ^ (k - 1) * (-1) ^ (p - k - 1) * ((p.choose k / p : ℕ) : L)
    with w677583
  have hS : μ S ≤ 1 := by
    refine w928385 μ hna _ _ zero_le_one fun k _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_neg_eq_map, map_one, one_pow, mul_one]
    exact (mul_le_mul (pow_le_one₀ (apply_nonneg μ w) hw) (w083233 _) (apply_nonneg μ _)
      zero_le_one).trans (le_of_eq (one_mul 1))
  have key : (w - 1) ^ p = (w ^ p - 1) + ((-1) ^ p + 1) + (p : L) * w * (-1) * S := by
    rw [sub_eq_add_neg w 1, add_pow_prime_eq hp w (-1)]
    ring
  have h2 : μ ((-1 : L) ^ p + 1) < 1 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have : ((-1 : L) ^ 2 + 1) = ((2 : ℕ) : L) := by push_cast; ring
      rw [this]
      exact w718895
    · rw [hodd.neg_one_pow, neg_add_cancel, map_zero]
      exact zero_lt_one
  have h3 : μ ((p : L) * w * (-1) * S) < 1 := by
    rw [map_mul, map_mul, map_mul, map_neg_eq_map, map_one, mul_one]
    calc μ (p : L) * μ w * μ S ≤ μ (p : L) * 1 * 1 := by
          gcongr
      _ < 1 := by simpa using w718895
  have w462571 : μ ((w - 1) ^ p) < 1 := by
    rw [key]
    exact (hna _ _).trans_lt (max_lt ((hna _ _).trans_lt (max_lt h h2)) h3)
  rwa [map_pow, pow_lt_one_iff_of_nonneg (apply_nonneg μ _) hp.ne_zero] at w462571

private lemma w725753 (hna : IsNonarchimedean μ) {p : ℕ} (hp : p.Prime)
    (w718895 : μ (p : L) < 1) (w083233 : ∀ n : ℕ, μ (n : L) ≤ 1) (a : ℕ) :
    ∀ w : L, μ w ≤ 1 → μ (w ^ (p ^ a) - 1) < 1 → μ (w - 1) < 1 := by
  induction a with
  | zero => intro w _ h; simpa using h
  | succ a ih =>
    intro w hw h
    rw [pow_succ', pow_mul] at h
    have hwp : μ (w ^ p) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (apply_nonneg μ w) hw
    exact w121392 μ hna hp w718895 w083233 hw (ih (w ^ p) hwp h)

private lemma w228321 (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma w369240 {K : Type*} [Field K] [IsAlgClosed K] (ν : MulRingNorm K)
    {m : ℕ} (hm : m ≠ 0) {z : K} (h : ν (z ^ m - 1) < 1) : ∃ ζ : K, ζ ^ m = 1 ∧ ν (z - ζ) < 1 := by
  set P : K[X] := X ^ m - C 1 with hP
  have w295639 : P.Monic := monic_X_pow_sub_C 1 hm
  have w728137 : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639 IsAlgClosed.card_roots_eq_natDegree
  have w000881 := congrArg (eval z) w728137
  rw [eval_multiset_prod, Multiset.map_map] at w000881
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, hP, eval_pow] at w000881
  have hν := congrArg ν w000881
  rw [map_multiset_prod, Multiset.map_map] at hν
  by_contra w713276
  push Not at w713276
  have : 1 ≤ (P.roots.map ((fun a => ν (z - a)))).prod := by
    refine w228321 _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have hr : a ^ m = 1 := by
      have := (mem_roots w295639.ne_zero).1 ha
      simpa [hP, sub_eq_zero] using this
    exact w713276 a hr
  simp only [Function.comp_def] at hν
  linarith

end Helpers

section w507421

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

private def w839741 : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg b) zero_le_one).trans (le_of_eq (one_mul 1))
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private def w610417 : Ideal (w839741 K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : K) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ‖((c * x : w839741 K) : K)‖ < 1
    change ‖(x : K)‖ < 1 at hx
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : K)‖ * ‖(x : K)‖ ≤ 1 * ‖(x : K)‖ := by gcongr; exact c.2
      _ < 1 := by simpa using hx

private instance w044510 : (w610417 K).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    change ¬ ‖((1 : w839741 K) : K)‖ < 1
    simp
  mem_or_mem' {x y} hxy := by
    change ‖((x * y : w839741 K) : K)‖ < 1 at hxy
    change ‖(x : K)‖ < 1 ∨ ‖(y : K)‖ < 1
    by_contra w713276
    push Not at w713276
    have hx : ‖(x : K)‖ = 1 := le_antisymm x.2 w713276.1
    have hy : ‖(y : K)‖ = 1 := le_antisymm y.2 w713276.2
    rw [Subring.coe_mul, norm_mul, hx, hy, mul_one] at hxy
    exact lt_irrefl _ hxy

private lemma w453471 {q : ℕ} (hq : 1 < q)
    (w613992 : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1) : Finite (w839741 K ⧸ w610417 K) := by
  classical
  set Q := w839741 K ⧸ w610417 K
  set P : Q[X] := X ^ q - X with hP
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (fun f => coeff f q) h
    simp [hP, coeff_X, hq.ne] at this
  refine Set.finite_univ_iff.1 ((P.roots.toFinset.finite_toSet).subset fun r _ => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub, eval_pow,
    eval_X, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  change ‖((x ^ q - x : w839741 K) : K)‖ < 1
  simpa using w613992 x x.2

end w507421

section Main

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

private lemma w866323 {q : ℕ} (hq : 1 < q)
    (w613992 : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1) {z : AlgebraicClosure K}
    (hz : spectralNorm K (AlgebraicClosure K) z ≤ 1) :
    ∃ i j : ℕ, i < j ∧ spectralNorm K (AlgebraicClosure K) (z ^ j - z ^ i) < 1 := by
  set μ : MulRingNorm (AlgebraicClosure K) :=
    (spectralMulAlgNorm K (AlgebraicClosure K)).toMulRingNorm
  have hμ : ∀ y, μ y = spectralNorm K (AlgebraicClosure K) y := fun _ => rfl
  have hna : IsNonarchimedean μ := isNonarchimedean_spectralNorm
  have := w453471 K hq w613992
  set O := w839741 K
  set I := w610417 K
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  set f := minpoly K z
  have hf : ∀ n, ‖f.coeff n‖ ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hint)).1 hz
  have w510431 : (↑f.coeffs : Set K) ⊆ O := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hf n
  set F := f.toSubring O w510431
  have w115941 : F.Monic := (monic_toSubring f O w510431).2 (minpoly.monic hint)
  have w203289 : F ≠ 1 := by
    intro h
    have w428092 : F.map O.subtype = f := map_toSubring f O w510431
    have hf1 : f = 1 := by rw [← w428092, h, Polynomial.map_one]
    exact minpoly.ne_one K z hf1
  set φ : O →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp O.subtype
  have w164261 : F.eval₂ φ z = 0 := by
    rw [← eval₂_map, map_toSubring, ← aeval_def]
    exact minpoly.aeval K z
  set n := F.natDegree
  set R : ℕ → O[X] := fun j => (X ^ j : O[X]) %ₘ F
  have hR : ∀ j, z ^ j = ∑ i ∈ Finset.range n, φ ((R j).coeff i) * z ^ i := by
    intro j
    calc z ^ j = (X ^ j : O[X]).eval₂ φ z := by simp
      _ = (R j + F * ((X ^ j : O[X]) /ₘ F)).eval₂ φ z := by rw [modByMonic_add_div]
      _ = (R j).eval₂ φ z := by rw [eval₂_add, eval₂_mul, w164261, zero_mul, add_zero]
      _ = _ := eval₂_eq_sum_range' φ (natDegree_modByMonic_lt _ w115941 w203289) z
  set c : ℕ → Fin n → O ⧸ I := fun j i => Ideal.Quotient.mk I ((R j).coeff i)
  have key : ∀ a b, c a = c b → μ (z ^ a - z ^ b) < 1 := by
    intro a b hab
    rw [hR a, hR b, ← Finset.sum_sub_distrib]
    refine w490990 μ hna _ _ zero_lt_one fun i hi => ?_
    have hmem : (R a).coeff i - (R b).coeff i ∈ I :=
      Ideal.Quotient.eq.1 (congrFun hab ⟨i, Finset.mem_range.1 hi⟩)
    rw [← sub_mul, ← map_sub, map_mul, map_pow]
    have hφ : μ (φ ((R a).coeff i - (R b).coeff i)) =
        ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ :=
      spectralNorm_extends _
    rw [hφ]
    calc ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ * μ z ^ i
        ≤ ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (apply_nonneg μ z) hz
      _ < 1 := by rw [mul_one]; exact hmem
  obtain ⟨a, b, w713276, hab⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases lt_or_gt_of_ne w713276 with h | h
  · refine ⟨a, b, h, ?_⟩
    rw [← hμ, map_sub_rev]
    exact key a b hab
  · exact ⟨b, a, h, key a b hab⟩

end Main

section Primes

variable {K : Type*} [NormedField K]

private lemma w864295 {n : ℕ} (hn : n ≠ 0) (h : ‖(n : K)‖ < 1) :
    ∃ p : ℕ, p.Prime ∧ ‖(p : K)‖ < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp at h
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul, norm_mul] at h
    obtain ⟨ha0, w055743⟩ := mul_ne_zero_iff.1 hn
    by_cases ha : ‖(a : K)‖ < 1
    · exact iha ha0 ha
    · push Not at ha
      exact ihb w055743 (lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) ha) h)

private lemma w191342 [IsUltrametricDist K] {p m : ℕ} (hp : p.Prime) (w859421 : ‖(p : K)‖ < 1)
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hcop : Nat.gcd p m = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hz : ((Nat.gcd p m : ℕ) : ℤ) = p * Nat.gcdA p m + m * Nat.gcdB p m := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hz
  have hK : (1 : K) = (p : K) * (Nat.gcdA p m : K) + (m : K) * (Nat.gcdB p m : K) := by
    have := congrArg (fun t : ℤ => (t : K)) hz
    push_cast at this
    exact this
  have h1 : (1 : ℝ) ≤ max ‖(p : K) * (Nat.gcdA p m : K)‖ ‖(m : K) * (Nat.gcdB p m : K)‖ := by
    rw [← norm_one (α := K)]
    conv_lhs => rw [hK]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hpa : ‖(p : K) * (Nat.gcdA p m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : K)‖ * ‖(Nat.gcdA p m : K)‖ ≤ ‖(p : K)‖ * 1 := by
          gcongr
          exact IsUltrametricDist.norm_intCast_le_one K _
      _ < 1 := by rwa [mul_one]
  have hmb : 1 ≤ ‖(m : K) * (Nat.gcdB p m : K)‖ := by
    rcases le_max_iff.1 h1 with h | h
    · exact absurd h (not_le.2 hpa)
    · exact h
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  rw [norm_mul] at hmb
  exact hmb.trans
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))

end Primes

theorem w619212 {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {q : ℕ} (hq : 1 < q) (w613992 : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1)
    {z : AlgebraicClosure K} (hz : spectralNorm K (AlgebraicClosure K) z ≤ 1) :
    spectralNorm K (AlgebraicClosure K) z < 1 ∨ ∃ (m : ℕ) (ζ : AlgebraicClosure K),
      ‖(m : K)‖ = 1 ∧ ζ ^ m = 1 ∧ spectralNorm K (AlgebraicClosure K) (z - ζ) < 1 := by
  set μ : MulRingNorm (AlgebraicClosure K) :=
    (spectralMulAlgNorm K (AlgebraicClosure K)).toMulRingNorm
  have hμ : ∀ y, μ y = spectralNorm K (AlgebraicClosure K) y := fun _ => rfl
  have hna : IsNonarchimedean μ := isNonarchimedean_spectralNorm
  have w855606 : ∀ k : K, μ (algebraMap K (AlgebraicClosure K) k) = ‖k‖ := fun k => spectralNorm_extends k
  have w083233 : ∀ n : ℕ, μ (n : AlgebraicClosure K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)) n, w855606]
    exact IsUltrametricDist.norm_natCast_le_one K n
  rcases hz.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  right
  have w922698 : μ z = 1 := heq
  obtain ⟨i, j, hij, w317799⟩ := w866323 hq w613992 hz
  have hd : μ (z ^ (j - i) - 1) < 1 := by
    have : z ^ j - z ^ i = z ^ i * (z ^ (j - i) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
    rw [← hμ, this, map_mul, map_pow, w922698, one_pow, one_mul] at w317799
    exact w317799
  have h4 : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN : ‖((2 ^ q - 2 : ℕ) : K)‖ < 1 := by
    have h2 : ‖(2 : K)‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have := w613992 2 h2
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    exact this
  obtain ⟨p, hp, w859421⟩ := w864295 (K := K) (by omega) hN
  have w718895 : μ (p : AlgebraicClosure K) < 1 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)) p, w855606]
    exact w859421
  obtain ⟨a, m, w527694, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j - i) (by omega) p hp.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  have hw : μ ((z ^ m) ^ (p ^ a) - 1) < 1 := by
    rw [← pow_mul, mul_comm, ← hdm]
    exact hd
  have w500811 : μ (z ^ m) ≤ 1 := by rw [map_pow, w922698, one_pow]
  have w172296 := w725753 μ hna hp w718895 w083233 a (z ^ m) w500811 hw
  obtain ⟨ζ, hζ, w752278⟩ := w369240 μ hm0 w172296
  exact ⟨m, ζ, w191342 hp w859421 w527694, hζ, w752278⟩

end w387988
