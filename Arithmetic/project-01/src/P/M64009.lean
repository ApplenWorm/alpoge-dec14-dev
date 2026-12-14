module
public import P.M90199
public import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w364882
open MvPolynomial w439130.V.w618655

def w420833 (r d : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (d + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem w827985 (r d : ℕ) : (w420833 r d).card ≤ (d + 1) ^ r := by
  unfold w420833
  refine Finset.card_image_le.trans ?_
  simp

theorem w828458 {R : Type} [CommSemiring R] {r d : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree ≤ d) : p.support ⊆ w420833 r d := by
  intro a ha
  have hle : ∀ i, a i ≤ d := by
    intro i
    have h1 : a i ≤ ∑ j ∈ a.support, a j := by
      by_cases h : i ∈ a.support
      · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) h
      · simp [Finsupp.notMem_support_iff.mp h]
    exact h1.trans ((le_totalDegree ha).trans hp)
  unfold w420833
  rw [Finset.mem_image]
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hle i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

theorem w387302 {K T : Type} [Field K] (S : Finset T) (x : T → K)
    (a b : T → ℤ) (e : ℕ) (hb : ∀ t ∈ S, b t ≠ 0) (hab : ∀ t ∈ S, (b t : K) * x t = a t)
    (ha : ∀ t ∈ S, (a t).natAbs ≤ 2 ^ e) (hb' : ∀ t ∈ S, (b t).natAbs ≤ 2 ^ e) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (e * S.card) ∧
      ∀ t ∈ S, ∃ z : ℤ, (z : K) = N * x t ∧ z.natAbs ≤ 2 ^ (e * S.card) := by
  classical
  refine ⟨∏ t ∈ S, (b t).natAbs, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun t ht => Int.natAbs_pos.mpr (hb t ht)
  · calc ∏ t ∈ S, (b t).natAbs ≤ ∏ _t ∈ S, 2 ^ e := Finset.prod_le_prod fun t ht => hb' t ht
      _ = 2 ^ (e * S.card) := by rw [Finset.prod_const, ← pow_mul]
  · intro t ht
    refine ⟨(b t).sign * a t * ∏ s ∈ S.erase t, ((b s).natAbs : ℤ), ?_, ?_⟩
    · have key : ((b t).natAbs : ℤ) = (b t).sign * b t := by
        rcases lt_or_gt_of_ne (hb t ht) with h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; omega
        · rw [Int.sign_eq_one_of_pos h]; omega
      have h1 : ((b t).natAbs : K) = ((b t).sign : K) * (b t : K) := by
        rw [← Int.cast_mul, ← key, Int.cast_natCast]
      rw [← Finset.mul_prod_erase S _ ht]
      push_cast
      rw [h1, ← hab t ht]
      simp only [Nat.cast_natAbs]
      ring
    · rw [← Nat.cast_prod, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (hb t ht),
        one_mul, Int.natAbs_natCast]
      calc (a t).natAbs * ∏ s ∈ S.erase t, (b s).natAbs
          ≤ 2 ^ e * (2 ^ e) ^ (S.erase t).card :=
            Nat.mul_le_mul (ha t ht) (Finset.prod_le_pow_card _ _ _ fun s hs =>
              hb' s (Finset.mem_of_mem_erase hs))
        _ = 2 ^ (e * S.card) := by
          rw [← pow_succ', Finset.card_erase_add_one ht, ← pow_mul]

private lemma w961540 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : v992012 g p) (m : σ →₀ ℕ) : (p.coeff m).natAbs ≤ 2 ^ g := by
  by_cases hm : m ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hp.2
  · rw [notMem_support_iff.mp hm]
    simp

private lemma w580338 {K : Type} [Field K] (p : MvPolynomial Empty ℤ) :
    aeval (Empty.elim : Empty → K) p = (p.coeff 0 : K) := by
  conv_lhs => rw [p.eq_C_of_isEmpty]
  simp

theorem w964475 {K : Type} [Field K] {s : ℕ} {x : K}
    (h : w913216 s (Empty.elim : Empty → K) x) :
    ∃ a b : ℤ, b ≠ 0 ∧ (b : K) * x = a ∧ a.natAbs ≤ 2 ^ s ∧ b.natAbs ≤ 2 ^ s := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := h
  rw [w580338] at w055743 hab
  rw [w580338] at hab
  refine ⟨a.coeff 0, b.coeff 0, ?_, hab, w961540 ha 0,
    w961540 hb 0⟩
  intro h0
  apply w055743
  simp [h0]

private lemma w826853 {K F : Type} [Field K] [Field F] [Algebra F K] {r : ℕ}
    (u : Fin r → K) (p : MvPolynomial (Fin r) F) (N B : ℕ)
    (hz : ∀ a, ∃ z : ℤ, (z : K) = N * algebraMap F K (p.coeff a) ∧ z.natAbs ≤ 2 ^ B) :
    ∃ q : MvPolynomial (Fin r) ℤ, q.totalDegree ≤ p.totalDegree ∧
      ∑ a ∈ q.support, (q.coeff a).natAbs ≤ p.support.card * 2 ^ B ∧
      aeval u q = N * aeval u p := by
  classical
  choose z w922698 hz2 using hz
  have hcoeff : ∀ m, (∑ a ∈ p.support, monomial a (z a)).coeff m =
      if m ∈ p.support then z m else 0 := by
    intro m
    rw [coeff_sum]
    simp [coeff_monomial]
  have hsupp : (∑ a ∈ p.support, monomial a (z a)).support ⊆ p.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    simp [h] at hm
  refine ⟨∑ a ∈ p.support, monomial a (z a), Finset.sup_mono hsupp, ?_, ?_⟩
  · calc ∑ a ∈ (∑ a ∈ p.support, monomial a (z a)).support,
          ((∑ a ∈ p.support, monomial a (z a)).coeff a).natAbs
        ≤ ∑ a ∈ p.support, ((∑ a ∈ p.support, monomial a (z a)).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ ∑ _a ∈ p.support, 2 ^ B := by
          refine Finset.sum_le_sum fun a ha => ?_
          simpa [hcoeff, ha] using hz2 a
      _ = p.support.card * 2 ^ B := by rw [Finset.sum_const, smul_eq_mul]
  · rw [map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast, w922698, Finsupp.prod]
    ring

theorem w366514 {K F : Type} [Field K] [Field F] [Algebra F K] {r : ℕ}
    (u : Fin r → K) (W : Polynomial (MvPolynomial (Fin r) F)) (hW : W.Monic) (x : K)
    (hx : W.eval₂ (aeval u).toRingHom x = 0) (N d B : ℕ) (hNB : N ≤ 2 ^ B)
    (w795580 : W.natDegree ≤ d) (w446516 : ∀ k, (W.coeff k).totalDegree ≤ d)
    (hz : ∀ k a, ∃ z : ℤ, (z : K) = N * algebraMap F K ((W.coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B) :
    ∃ P : Polynomial (MvPolynomial (Fin r) ℤ), P.Monic ∧ P.natDegree = W.natDegree ∧
      w596923 ((r + B + 1) * (d + 1)) P ∧ P.eval₂ (aeval u).toRingHom ((N : K) * x) = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, W.natDegree = n := ⟨_, rfl⟩
  rw [hn] at w795580 ⊢
  choose Q w382668 w723079 w075955 using fun k => w826853 u (W.coeff k) N B (hz k)
  set f : ℕ → MvPolynomial (Fin r) ℤ := fun k => C ((N : ℤ) ^ (n - k - 1)) * Q k with hf
  have w492834 :
      (∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt _
  have hmonic :
      (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).Monic :=
    Polynomial.monic_X_pow_add w492834
  have hsum : ∀ k, (∑ i : Fin n, if k = (i : ℕ) then f i else 0) = if k < n then f k else 0 := by
    intro k
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext h.symm) hi
      · simp
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ i.isLt) hk
  have hcoeff : ∀ k,
      (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff k
      = (if k = n then 1 else 0) + if k < n then f k else 0 := by
    intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, ← hsum k]
    simp only [Polynomial.coeff_C_mul_X_pow]
  have L := fun (g g' : ℕ) (P Q : MvPolynomial (Fin r) ℤ) => w951798 (Fin r) (Fin r) g g' P Q
  have hg : B * d + (d * r + B + d) ≤ (r + B + 1) * (d + 1) := by nlinarith
  have hQb : ∀ k, v992012 (d * r + B + d) (Q k) := by
    intro k
    refine ⟨(w382668 k).trans ((w446516 k).trans (by omega)), (w723079 k).trans ?_⟩
    calc (W.coeff k).support.card * 2 ^ B ≤ (d + 1) ^ r * 2 ^ B :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card (w828458 (w446516 k))).trans
            (w827985 r d))
      _ ≤ (2 ^ d) ^ r * 2 ^ B :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self) r)
      _ ≤ 2 ^ (d * r + B + d) := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfb : ∀ k, v992012 ((r + B + 1) * (d + 1)) (f k) := by
    intro k
    have hc : ((N : ℤ) ^ (n - k - 1)).natAbs ≤ 2 ^ (B * d) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast, pow_mul]
      calc N ^ (n - k - 1) ≤ (2 ^ B) ^ (n - k - 1) := Nat.pow_le_pow_left hNB _
        _ ≤ (2 ^ B) ^ d := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega)
    have hC := (L (B * d) 0 0 0).2.2.2.1 _ hc
    have w728137 :=
      (L (B * d) (d * r + B + d) (C ((N : ℤ) ^ (n - k - 1))) (Q k)).2.2.2.2.2.2.1 hC (hQb k)
    exact (L _ _ (f k) 0).1 hg w728137
  refine ⟨_, hmonic, ?_, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
    nlinarith
  · rw [hcoeff k]
    by_cases w999132 : k = n
    · subst w999132
      have h1 := (L ((r + B + 1) * (d + 1)) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
      simpa using h1
    · simp only [w999132, ↓reduceIte, zero_add]
      split_ifs
      · exact hfb k
      · exact (L ((r + B + 1) * (d + 1)) 0 0 0).2.1
  · have w436129 : ∀ i,
        (aeval u).toRingHom (f i) = (N : K) ^ (n - i - 1) * (N * aeval u (W.coeff i)) := by
      intro i
      simp [hf, w075955]
    have hx' : ∑ i ∈ Finset.range n, aeval u (W.coeff i) * x ^ i + x ^ n = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, hn, Finset.sum_range_succ] at hx
      have h1 : W.coeff n = 1 := hn ▸ hW.coeff_natDegree
      rw [h1, map_one, one_mul] at hx
      simpa using hx
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, w436129]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (N : K) ^ (n - i - 1) * (N * aeval u (W.coeff i)) * ((N : K) * x) ^ i) n]
    have w220495 : ∀ i ∈ Finset.range n, (N : K) ^ (n - i - 1) * (N * aeval u (W.coeff i)) *
        ((N : K) * x) ^ i = (N : K) ^ n * (aeval u (W.coeff i) * x ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_pow, show (N : K) ^ n = (N : K) ^ (n - i - 1) * N * N ^ i by
        rw [← pow_succ, ← pow_add]; congr 1; omega]
      ring
    rw [Finset.sum_congr rfl w220495, ← Finset.mul_sum, mul_pow, ← mul_add, add_comm (x ^ n), hx',
      mul_zero]

end w439130.w364882
