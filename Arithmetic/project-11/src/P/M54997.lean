import P.M53350
import P.M18837
import P.M57859
import P.M77875

section

namespace w403962.w759676.w393822

open MvPolynomial IntermediateField w945755

section Constants

theorem w677033 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    v721114 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (w403962.w162380 c).trans_le h⟩

theorem w176629 {X a : ℕ} {σ : Type} {c : ℤ}
    (h : v721114 X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (w403962.w162380 c).symm.trans_le h.2

end Constants

section w474616

variable (w928473 : w287648) {X s : ℕ} (hX : 2 ≤ X)
include w928473 hX

private theorem w929483 {a : ℕ} (f : ℕ → w658516 s) :
    ∀ n : ℕ, (∀ k < n, v489348 X a (f k)) → v489348 X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using w403454 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using w752378 w928473 hX
      (w929483 f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end w474616

theorem w121366 {s : ℕ} (P : w222586 s) :
    ((v671116 P : w658516 s) : w384117 s) =
      algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem w078960 (w928473 : w287648) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (w222586 s)) (hq : w901085 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : w658516 s) (hτ : v489348 X β τ) :
    ∃ z : w658516 s, v489348 X ((n + 1) * β + (n + 1)) z ∧
      (z : w384117 s) ∈ (w932981 s)⟮(τ : w384117 s)⟯ ∧
      ∀ (χ : w658516 s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp v671116) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), v671116 (q.coeff k) * (h₀ : w658516 s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine w929483 w928473 hX _ (n + 1) fun k hk => ?_
    refine w622312 w928473 hX (w266276 w928473 hX (w266276 w928473 hX (w789425 w928473 hX (hq.2 k))
      (v246557 w928473 hX (v555593 h₀ hh) (n - k))) (v246557 w928473 hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : w222586 s) : ((v671116 P : w658516 s) : w384117 s) ∈ (w932981 s)⟮(τ : w384117 s)⟯ := by
      rw [w121366]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem w542973 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, w527694⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, w527694, by rwa [← Polynomial.aeval_def]⟩
  have w795580 : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y w527694.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ w795580

section w065918

variable {s r : ℕ} (e : Fin s → ℕ)

def w771942 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def w887637 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem w336269 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (w771942 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [w771942, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem w194413 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (w771942 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [w771942, Matrix.mul_apply, Pi.single_apply]

theorem w107504 : w771942 (r := r) e * w887637 (r := r) e = 1 := by
  ext (i | j) l
  · rw [w336269]
    simp [w887637, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [w194413]
    cases j using Fin.cases <;> simp [w887637, Matrix.one_apply, Pi.single_apply, eq_comm]

def w285238 (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem w127650 : w887637 (r := r) e * w771942 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (w285238 s r).symm).mp (w107504 e)

theorem w210595 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * w887637 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [w887637, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem w210991 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * w887637 (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [w887637, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem w407462 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * w887637 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [w887637, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end w065918

end w403962.w759676.w393822
