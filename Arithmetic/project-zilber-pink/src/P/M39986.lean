module
public import P.M61187
public import P.M44118

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {S : Type} [CommRing S]

theorem v779542 (h0 : c 0 = 1) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N, (c i : S) * 0 ^ i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp [Finset.sum_range_succ', h0]

theorem w549482 (n : ℕ) : p ^ n ≠ 0 := (pow_pos (Fact.out : p.Prime).pos n).ne'

theorem w568065 (h0 : c 0 = 1) (n : ℕ) (ν : S) : w360443 c n (0 : WittVector p S) ν = 1 := by
  simp only [w360443, WittVector.zero_coeff, zero_mul]
  exact Finset.prod_eq_one fun _ _ => v779542 h0 (w549482 n)

theorem w234910 (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p S) : w360443 c n ξ 0 = 1 := by
  simp only [w360443, zero_pow (w549482 _), mul_zero]
  exact Finset.prod_eq_one fun _ _ => v779542 h0 (w549482 n)

theorem w421609 (h0 : c 0 = 1) {n n' : ℕ} (hn : n ≤ n') (ξ : WittVector p S) {ν : S}
    (hν : ν ^ p ^ n = 0) : w360443 c n' ξ ν = w360443 c n ξ ν := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w573381 : ∀ i, p ^ n ≤ i → ν ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold w360443
  rw [← Finset.prod_range_mul_prod_Ico _ hn, Finset.prod_eq_one (s := Finset.Ico n n'), mul_one]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right hp hn),
      Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    intro i hi
    rw [mul_pow, ← pow_mul, w573381 _ ((Finset.mem_Ico.1 hi).1.trans
      (Nat.le_mul_of_pos_left i (pow_pos hp k))), mul_zero, mul_zero]
  · intro k hk
    rw [w573381 _ (Nat.pow_le_pow_right hp (Finset.mem_Ico.1 hk).1), mul_zero]
    exact v779542 h0 (w549482 n')

theorem w100237 (hc : w653020 p c) (hp : (p : S) = 0) {n : ℕ} {ν : S} (hν : ν ^ p ^ n = 0)
    (ξ : WittVector p S) : w360443 c n ξ ν * w360443 c n (-ξ) ν = 1 := by
  have h := hc.add S hp n ν hν ξ (-ξ)
  rwa [add_neg_cancel, w568065 hc.zero, eq_comm] at h

theorem w609277 (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) {ξ : WittVector p S}
    (hξ : ∀ k ≠ j, ξ.coeff k = 0) (ν : S) :
    w360443 c n ξ ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff j * ν ^ p ^ j) ^ i := by
  unfold w360443
  refine Finset.prod_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => ?_
  simp only [hξ k hk, zero_mul]
  exact v779542 h0 (w549482 n)

variable {K : Type} [CommRing K] [Algebra K S]

theorem w913582 (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p K) (ν : S) :
    ∃ g : Polynomial K, g.coeff 0 = 1 ∧
      w360443 c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨w360443 c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [w360443, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, WittVector.map_coeff, Polynomial.eval_C,
      Polynomial.eval_X]
    exact w234910 h0 n ξ
  · simp only [w360443, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff,
      Polynomial.aeval_C, Polynomial.aeval_X]

theorem w713358 {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (g : Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  refine Polynomial.induction_on' g (fun f f' hf hf' => ?_) (fun s a => ?_)
  · rw [map_add]
    exact N.add_mem hf hf'
  · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact N.smul_mem a (h s)

theorem w066430 {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N)
    {g : Polynomial K} (hg : g.coeff 0 = 1) : Polynomial.aeval ν g - 1 ∈ N := by
  have h' : ∀ s, ν ^ s ∈ N.comap (LinearMap.mulLeft K ν) := fun s => by
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← pow_succ'] using h s
  rw [← Polynomial.X_mul_divX_add g, hg, map_one, map_add, map_mul, Polynomial.aeval_X, map_one,
    add_sub_cancel_right]
  exact w713358 h' g.divX

theorem w336014 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (z : ℤ) : w360443 c n (z : WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := w913582 h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ w713358 h g

theorem w693599 (h0 : c 0 = 1) {N : Submodule K S} {ν : S}
    (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ) (z : ℤ) : w360443 c n (z : WittVector p S) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := w913582 h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ w066430 h hg0

theorem w510832 (K : Type) [CommRing K] [CharP K p] [Algebra K S] (h0 : c 0 = 1) {n j : ℕ}
    (hj : j < n) (ν : S) :
    w360443 c n ((((p : ℤ) ^ j : ℤ)) : WittVector p S) ν =
      ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ν ^ p ^ j) ^ i := by
  have hz : ((((p : ℤ) ^ j : ℤ)) : WittVector p S) =
      WittVector.map (algebraMap K S) ((p : WittVector p K) ^ j) := by
    simp
  rw [hz, w609277 h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]

theorem w615741 (hp : (p : S) = 0) (ξ : WittVector p S) (i k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  nontriviality S
  haveI : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  exact WittVector.iterate_frobenius_coeff ξ i k

theorem w545170 (z : ℤ) (i : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z : WittVector p S) = z := by
  induction i <;> simp [Function.iterate_succ_apply', *]

end w357961.w560388.w846893.w458571
