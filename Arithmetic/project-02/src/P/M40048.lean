import P.M80082
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Homogenize

noncomputable section
namespace w439130.Flat.v033979
namespace w750346
open Polynomial Finset

variable {K : Type*} [Field K]

def w305247 (p : ℕ) : K[X] := ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j

lemma w393204 (p m : ℕ) :
    (w305247 p : K[X]).coeff m = if 0 < m ∧ m < p then (m : K)⁻¹ else 0 := by
  simp only [w305247, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_Ioo]

lemma w130206 (p : ℕ) : (w305247 p : K[X]).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [w393204]
  have : ¬ (0 < m ∧ m < p) := by
    have : p < m := by exact_mod_cast hm
    omega
  simp [this]

def low (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff m) * X ^ m

def high (p : ℕ) (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff (m + p)) * X ^ m

lemma w291854 (f : K[X]) (δ : ℕ) : (low f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma w302133 (p : ℕ) (f : K[X]) (δ : ℕ) : (high p f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma w943964 {p δ : ℕ} (f : K[X]) (hδ : δ < p) (hf : f.natDegree ≤ p + δ)
    (hmid : ∀ m, δ < m → m < p → f.coeff m = 0) : f = low f δ + X ^ p * high p f δ := by
  ext m
  simp only [coeff_add, low, high, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow_mul']
  rw [Finset.sum_ite_eq]
  by_cases h1 : m ≤ δ
  · have : ¬ p ≤ m := by omega
    simp [this, mem_range, Nat.lt_succ_iff.mpr h1]
  · by_cases h2 : m < p
    · have : ¬ p ≤ m := by omega
      simp [this, mem_range, hmid m (by omega) h2, h1]
    · have h3 : p ≤ m := by omega
      simp only [h3, if_true]
      rw [Finset.sum_ite_eq]
      by_cases h4 : m - p ≤ δ
      · simp [mem_range, Nat.lt_succ_iff.mpr h4, Nat.sub_add_cancel h3]
        omega
      · have h5 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mem_range, h5]
        omega

variable (K) in
def w630136 (n : ℕ) : K[X] := ∏ j ∈ Icc 1 n, (X + C (j : K))

lemma w495224 (n : ℕ) : (w630136 K n).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

lemma w811826 (n : ℕ) (x : K) : (w630136 K n).eval x = ∏ j ∈ Icc 1 n, (x + j) := by
  simp [w630136, eval_prod]

def w871098 (n : ℕ) (s : Finset ℕ) (k : ℕ) : K :=
  Lagrange.nodalWeight s (fun k : ℕ => (k : K)) k * (w630136 K n).eval (k : K)

variable (K) in
def w848040 (n : ℕ) (s : Finset ℕ) : K[X] := ∑ k ∈ s, C (w871098 n s k) * X ^ k

lemma w264559 (n : ℕ) (s : Finset ℕ) (g : K[X]) (m : ℕ) (hs : ∀ k ∈ s, k ≤ m) :
    (w848040 K n s * g).coeff m = ∑ k ∈ s, w871098 n s k * g.coeff (m - k) := by
  simp only [w848040, Finset.sum_mul, finset_sum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  exact sum_congr rfl fun k hk => by simp [hs k hk]

section CharP
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma w778202 (s : Finset ℕ) (hs : ∀ k ∈ s, k < p) :
    Set.InjOn (fun k : ℕ => (k : K)) s := by
  intro a ha b hb hab
  have := (CharP.natCast_eq_natCast K p).mp hab
  exact Nat.ModEq.eq_of_lt_of_lt this (hs a ha) (hs b hb)

lemma w862160 {a b : ℕ} (h1 : a < b) (h2 : b < a + p) : (b : K) ≠ (a : K) := by
  intro h
  have := (CharP.natCast_eq_natCast K p).mp h
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp this.symm
  have := Nat.le_of_dvd (by omega) h3
  omega

lemma w954690 (n : ℕ) (s : Finset ℕ) (m : ℕ) (w217862 : ∀ k ∈ s, k < p) (hcard : n < s.card)
    (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) * (w848040 K n s * w305247 p).coeff m =
      (w630136 K n).eval (m : K) := by
  have hinj := w778202 (K := K) p s w217862
  have w925635 : ∀ k ∈ s, (m : K) ≠ (fun k : ℕ => (k : K)) k :=
    fun k hk => w862160 (K := K) p (hs k hk).1 (hs k hk).2
  have w795580 : (w630136 K n).degree < s.card := by
    have := w495224 (K := K) n
    calc (w630136 K n).degree ≤ (w630136 K n).natDegree := degree_le_natDegree
      _ < s.card := by exact_mod_cast (lt_of_le_of_lt this hcard)
  conv_rhs => rw [Lagrange.eq_interpolate hinj w795580]
  rw [Lagrange.eval_interpolate_not_at_node _ w925635,
    w264559 n s _ m fun k hk => (hs k hk).1.le]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 := hs k hk
  rw [w393204, if_pos (by omega), Nat.cast_sub h1.1.le, w871098]
  ring

lemma w166401 {n m : ℕ} (hpn : p = 2 * n + 1) (h1 : n < m) (h2 : m < p) :
    (w630136 K n).eval (m : K) = 0 := by
  rw [w811826]
  refine prod_eq_zero (i := p - m) (by rw [mem_Icc]; omega) ?_
  rw [← Nat.cast_add, Nat.add_sub_cancel' h2.le, CharP.cast_eq_zero]

lemma w416239 {n : ℕ} (hpn : p = 2 * n + 1) : (w630136 K n).eval 0 ≠ 0 := by
  rw [w811826, prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  rw [zero_add, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma w675793 (n N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) : (w848040 K n s).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (hs k hk)

lemma w027009 (n : ℕ) (s : Finset ℕ) : (w848040 K n s).coeff 0 = if 0 ∈ s then w871098 n s 0 else 0 := by
  simp only [w848040, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma w512615 (s : Finset ℕ) (m : ℕ) (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun k hk => w862160 (K := K) p (hs k hk).1 (hs k hk).2

theorem w307188 {n : ℕ} (hpn : p = 2 * n + 1) : ∃ (b a r : Fin 2 → K[X]) (κ : K), κ ≠ 0 ∧
    (∀ i : Fin 2, (b i).natDegree ≤ n + i ∧ (a i).natDegree ≤ n + i ∧ (r i).natDegree ≤ n + i ∧
      b i * w305247 p = a i + X ^ p * r i) ∧
    b 1 * a 0 - b 0 * a 1 = C κ * X ^ p := by
  have hn : 1 ≤ n := by have := hp.out.two_le; omega
  set s0 : Finset ℕ := range (n + 1)
  set s1 : Finset ℕ := Icc 1 (n + 1)
  set w277002 := w848040 K n s0
  set w747348 := w848040 K n s1
  have w055743 : w277002.natDegree ≤ n := w675793 n n s0 fun k hk => by
    simp only [s0, mem_range] at hk; omega
  have hb1 : w747348.natDegree ≤ n + 1 := w675793 n (n + 1) s1 fun k hk => by
    simp only [s1, mem_Icc] at hk; omega
  have hl := w130206 (K := K) p
  have w827485 : ∀ k ∈ s0, k < p := fun k hk => by simp only [s0, mem_range] at hk; omega
  have w100405 : ∀ k ∈ s1, k < p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
  have hc0 : n < s0.card := by simp [s0]
  have hc1 : n < s1.card := by simp [s1]
  have w834183 : ∀ m, n < m → m < p → (w277002 * w305247 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s0, k < m ∧ m < k + p := fun k hk => by simp only [s0, mem_range] at hk; omega
    have key := w954690 (K := K) p n s0 m w827485 hc0 hs
    rw [w166401 p hpn h1 h2] at key
    exact (mul_eq_zero.mp key).resolve_left (w512615 p s0 m hs)
  have w712339 : ∀ m, n + 1 < m → m < p → (w747348 * w305247 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s1, k < m ∧ m < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := w954690 (K := K) p n s1 m w100405 hc1 hs
    rw [w166401 p hpn (by omega) h2] at key
    exact (mul_eq_zero.mp key).resolve_left (w512615 p s1 m hs)
  have w046003 : (w747348 * w305247 p).coeff p ≠ 0 := by
    have hs : ∀ k ∈ s1, k < p ∧ p < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := w954690 (K := K) p n s1 p w100405 hc1 hs
    rw [CharP.cast_eq_zero] at key
    intro h0
    rw [h0, mul_zero] at key
    exact w416239 p hpn key.symm
  have e0 := w943964 (w277002 * w305247 p) (show n < p by omega)
    ((natDegree_mul_le).trans (by omega)) w834183
  have e1 := w943964 (w747348 * w305247 p) (show n + 1 < p by omega)
    ((natDegree_mul_le).trans (by omega)) w712339
  set a0 := low (w277002 * w305247 p) n
  set w575353 := high p (w277002 * w305247 p) n
  set a1 := low (w747348 * w305247 p) (n + 1)
  set r1 := high p (w747348 * w305247 p) (n + 1)
  set g := w277002 * r1 - w747348 * w575353
  have w557112 : w747348 * a0 - w277002 * a1 = X ^ p * g := by
    simp only [g]; linear_combination (-w747348) * e0 + w277002 * e1
  have w795580 : (w747348 * a0 - w277002 * a1).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have : a0.natDegree ≤ n := w291854 _ _; omega)
    · exact natDegree_mul_le.trans (by have : a1.natDegree ≤ n + 1 := w291854 _ _; omega)
  have hg : g = C (g.coeff 0) := by
    by_cases hg0 : g = 0
    · rw [hg0]; simp
    · apply eq_C_of_natDegree_eq_zero
      rw [w557112, natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at w795580
      omega
  have hκ : g.coeff 0 ≠ 0 := by
    have w506356 : w747348.coeff 0 = 0 := by rw [w027009]; simp [s1]
    have w519435 : w277002.coeff 0 ≠ 0 := by
      rw [w027009, if_pos (by simp [s0]), w871098]
      refine mul_ne_zero (Lagrange.nodalWeight_ne_zero (w778202 p s0 w827485) (by simp [s0])) ?_
      simpa using w416239 (K := K) p hpn
    have w535795 : r1.coeff 0 = (w747348 * w305247 p).coeff p := by
      simp only [r1, high, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]; simp
    simp only [g, coeff_sub, mul_coeff_zero, w506356, zero_mul, sub_zero, w535795]
    exact mul_ne_zero w519435 w046003
  refine ⟨![w277002, w747348], ![a0, a1], ![w575353, r1], g.coeff 0, hκ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨w055743, w291854 _ _, w302133 _ _ _, e0⟩
    · exact ⟨hb1, w291854 _ _, w302133 _ _ _, e1⟩
  · show w747348 * a0 - w277002 * a1 = C (g.coeff 0) * X ^ p
    rw [w557112, mul_comm]
    exact congrArg (· * X ^ p) hg

end CharP

lemma w130074 (f : K[X]) : (f.comp (X + 1)).natDegree ≤ f.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

lemma w639931 (p : ℕ) :
    ((X + 1 : K[X]) ^ p).homogenize p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  apply homogenize_eq_of_isHomogeneous
  · simpa using ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).pow p
  · simp

lemma w359706 (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : K) = (-1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : ((p.choose (j + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact hp.out.dvd_choose_self (by omega) hj
    have h2 : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rwa [Nat.sub_add_cancel hp.out.one_lt.le] at this
    rw [h2, Nat.cast_add] at h1
    rw [pow_succ, ← ih (by omega)]
    linear_combination h1

lemma w096689 (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ) * ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k =
      ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k := by
  set z := WittVector.teichmuller p (X - 1 : ℤ[X]) + 1
  have hg : WittVector.ghostComponent 1 z = (X - 1) ^ p + 1 := by
    simp [z, WittVector.ghostComponent_teichmuller]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at hg
  have h0 : z.coeff 0 = X := by
    simp [z, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, h0] at hg
  have h3 : (p : ℤ[X]) * z.coeff 1 = (X - 1) ^ p + 1 - X ^ p := by
    rw [← hg]; simp
  rw [← h3, show (p : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]

lemma w574213 (hSC : w672365) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    MvPolynomial.aeval ![(X - 1 : (w357961.w080701.w702044 p)[X]), 1] (v978183 p) = w305247 p := by
  have w081924 := ((hSC p hp2).2 (w357961.w080701.w702044 p)[X] (WittVector.teichmuller p (X - 1)) 1).1
  have t1 : (WittVector.teichmuller p (X - 1 : (w357961.w080701.w702044 p)[X])).coeff 1 = 0 := by
    apply WittVector.teichmuller_coeff_pos; norm_num
  have t2 : (1 : WittVector p (w357961.w080701.w702044 p)[X]).coeff 1 = 0 := by
    apply WittVector.one_coeff_eq_of_pos; norm_num
  rw [t1, t2, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero, zero_add, zero_add] at w081924
  rw [← w081924]
  have w428092 : WittVector.map (Polynomial.mapRingHom (Int.castRingHom (w357961.w080701.w702044 p)))
      (WittVector.teichmuller p (X - 1 : ℤ[X]) + 1) = WittVector.teichmuller p (X - 1) + 1 := by
    simp [WittVector.map_teichmuller]
  rw [← w428092, WittVector.map_coeff]
  ext k
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  set w973183 := ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k
  have hk := w096689 p k
  have hc : ((X - 1 : ℤ[X]) ^ p).coeff k = (-1) ^ (p - k) * (p.choose k : ℤ) := by
    rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  rw [coeff_sub, coeff_add, hc, coeff_one, coeff_X_pow] at hk
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [w393204]
  split_ifs with h
  · obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (show k ≠ 0 by omega) h.2
    have hz : w973183 = (-1) ^ (p - k) * q := by
      rw [if_neg (by omega), if_neg (by omega), hq] at hk
      apply mul_left_cancel₀ hpz
      push_cast at hk ⊢
      linear_combination hk
    have w423175 : (p - 1).choose (k - 1) = q * k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel (by omega : 1 ≤ k), hq] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [this]; ring)
    have h1 := w359706 (K := w357961.w080701.w702044 p) p (k - 1) (by omega)
    rw [w423175] at h1
    push_cast at h1
    apply eq_inv_of_mul_eq_one_left
    rw [hz]
    push_cast
    have h4 : ((-1 : w357961.w080701.w702044 p) ^ (p - k)) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show p - k + (k - 1) = p - 1 by omega]
      exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    linear_combination ((-1 : w357961.w080701.w702044 p) ^ (p - k)) * h1 + h4
  · have hz : w973183 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hpz
      rw [hk]
      by_cases h0 : k = 0
      · subst h0
        simp [hodd.neg_one_pow, hp.out.ne_zero.symm]
      · by_cases hkp : k = p
        · subst hkp; simp [h0]
        · have : p < k := by omega
          simp [h0, hkp, Nat.choose_eq_zero_of_lt this]
    simp [hz]

lemma w735474 (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(X - 1 : K[X]), 1] q).comp (X + 1) = MvPolynomial.aeval ![X, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [add_comp, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mul_comp, hf, MvPolynomial.aeval_X]
    fin_cases i <;> simp

lemma w795180 (hSC : w672365) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    v978183 p = ((w305247 p : (w357961.w080701.w702044 p)[X]).comp (X + 1)).homogenize p := by
  symm
  apply homogenize_eq_of_isHomogeneous ((hSC p hp2).1)
  rw [← w574213 hSC p hp2, w735474]

end w750346

open w750346 Polynomial in
theorem w016167 : w750346 := by
  intro hSC p _ hp2
  obtain ⟨n, hpn⟩ : ∃ n, p = 2 * n + 1 :=
    ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega⟩
  obtain ⟨b, a, r, κ, hκ, h, w557112⟩ := w307188 (K := w357961.w080701.w702044 p) p hpn
  have hl : ((w305247 p : (w357961.w080701.w702044 p)[X]).comp (X + 1)).natDegree ≤ p :=
    (w130074 _).trans (w130206 p)
  have hX : ((X + 1 : (w357961.w080701.w702044 p)[X]) ^ p).natDegree ≤ p :=
    natDegree_pow_le.trans (by rw [show (X + 1 : (w357961.w080701.w702044 p)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one])
  refine ⟨fun i => ((b i).comp (X + 1)).homogenize (n + i),
    fun i => ((a i).comp (X + 1)).homogenize (n + i), κ, hκ, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := i.isLt
    exact ⟨n + i, isHomogeneous_homogenize _, isHomogeneous_homogenize _, by omega, by omega⟩
  · obtain ⟨hb, ha, hr, e⟩ := h i
    have e' : (b i).comp (X + 1) * (w305247 p).comp (X + 1) =
        (a i).comp (X + 1) + (X + 1) ^ p * (r i).comp (X + 1) := by
      have h2 : (b i * w305247 p).comp (X + 1) = (a i + X ^ p * r i).comp (X + 1) := by rw [e]
      rwa [mul_comp, add_comp, mul_comp, X_pow_comp] at h2
    rw [w795180 hSC p hp2]
    refine ⟨-((r i).comp (X + 1)).homogenize (n + i), ?_⟩
    rw [← homogenize_one, ← homogenize_mul _ _ (by simp) ((w130074 _).trans ha),
      ← homogenize_mul _ _ ((w130074 _).trans hb) hl, add_comm (n + (i : ℕ)) p,
      ← homogenize_sub, ← w639931, mul_neg, ← homogenize_mul _ _ hX
        ((w130074 _).trans hr), ← homogenize_neg]
    congr 1
    linear_combination (-1 : (w357961.w080701.w702044 p)[X]) * e'
  · obtain ⟨w055743, ha0, -, -⟩ := h 0
    obtain ⟨hb1, w350689, -, -⟩ := h 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at w055743 ha0 hb1 w350689 ⊢
    rw [← homogenize_mul _ _ ((w130074 _).trans hb1)
        ((w130074 _).trans ha0),
      ← homogenize_mul _ _ ((w130074 _).trans w055743)
        ((w130074 _).trans w350689),
      show n + 1 + n = p by omega, show n + (n + 1) = p by omega, ← homogenize_sub,
      ← w639931, ← homogenize_C_mul]
    congr 1
    have h2 : (b 1 * a 0 - b 0 * a 1).comp (X + 1) = (C κ * X ^ p).comp (X + 1) := by rw [w557112]
    rwa [sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_pow_comp] at h2

end w439130.Flat.v033979
