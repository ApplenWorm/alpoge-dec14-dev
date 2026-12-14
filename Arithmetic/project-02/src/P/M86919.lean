module
public import P.M31713
public import P.M09964

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace v100803

section Level
variable {R : Type} [CommRing R] (ν : v100803 R) {G : ℕ → ℕ} (hG : w767388 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem w748843 (hp : ν.v185148.size p ≤ G^[i] b) (hq : ν.v185148.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.w634057 hG (ν.w940624 hG hq _) (ν.v827238 hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.w634057 hG (ν.w940624 hG hp _) (ν.v827238 hG)

private theorem w727676 {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.v185148.size (f : R[X]) ≤ G^[j + 1] b := by
  have w795580 : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.w810820 hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le w795580.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (w795580.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.v827238 hG

theorem w014122 (hp : ν.v185148.size p ≤ G^[i] b) (hq : ν.v185148.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.v743440 hG (hG.w623132 (hG.v707039 hm hn)) (ν.w748843 hG hp hq)
  exact hG.up h (by omega)

theorem w677506 (hp : ν.v185148.size p ≤ G^[i] b) (hq : ν.v185148.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (w527694 : p.natDegree ≤ m) (w516914 : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.v185148.size u ≤ G^[i + 9] b ∧ ν.v185148.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q w527694 w516914 w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q w527694 w516914) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.w623132 (hG.up (hG.v707039 hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.w167952 hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.w375322 hG (hG.w623132 (hG.v707039 hm hn)) (ν.w748843 hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.w634057 hG (ν.v207317 hG) (ν.v827238 hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.w727676 hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.w727676 hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem w957253 {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.v185148.size M.charpoly ≤ G^[i + 6] b := by
  have w023342 : ∀ k l, ν.v185148.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.v185148.v796781 hG ?_ (hG.up (ν.w655083 hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.v185148.w634057 hG (ν.w610292 hG) (ν.v185148.v827238 hG)
  exact hG.up (ν.v185148.v743440 hG (hG.up hα (by omega)) w023342) (by omega)

theorem w395765 {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.w284285.size E ≤ G^[i] b) :
    ν.v185148.size (w650994 n E) ≤ G^[i + 9] b := by
  have hd : ν.v185148.v185148.size (derivative E) ≤ G^[i + 4] b := ν.v185148.w264976 hG hE
  have h := ν.v185148.w014122 hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.v796781 (y := 1) (hG.up hn (by omega)))
  simpa [w650994] using h

theorem w772112 [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.v185148.size p ≤ G^[i] b) : ν.v185148.size (w106220 n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.v749740 hn)
  have w157548 : ν.v185148.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.v185148.v904578 hG (hG.up (ν.w655083 hG hc) (by omega)) (ν.w264976 hG hp)
  have w023342 : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.v185148.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.v185148.v049081 hG (ν.w610292 hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.v185148.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.v185148.v904578 hG (hG.up hp (by omega)) hX
    exact ν.w940624 hG (ν.w653387 hG (hG.up hmul (by omega)) w157548) k
  have h := ν.w957253 hG (hG.w623132 (hG.up hn (by omega))) w023342
  exact hG.up h (by omega)

end Level

private theorem w079591 {R : Type} [CommRing R] [Algebra ℚ R] (ν : v100803 R) {G : ℕ → ℕ} (hG : w767388 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.v185148.size p ≤ G^[i] b →
      ν.v185148.size (w850227 r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (w128588 r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [w850227] using ν.w610292 hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.w772112 hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (w106220 r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have w378092 : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.v185148.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ w378092
    refine ⟨?_, fun a => ?_⟩
    · have := ν.w702655 hG h₁' hp'
      simp only [w850227]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.w214703 hG h₁' (ν.v827238 hG)
        simp only [w128588, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [w128588, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem w728736 {R : Type} [CommRing R] [Algebra ℚ R] (ν : v100803 R) {G : ℕ → ℕ} (hG : w767388 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.v185148.size p ≤ b) :
    ν.v185148.size (w850227 r p) ≤ w126701 G b ∧ ∀ a, ν.size (w128588 r p a) ≤ w126701 G b := by
  obtain ⟨h₁, h₂⟩ := w079591 ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.v749740 (hG.v904578 (hG.v764192 (i := 0) (x := 26) (by norm_num)) (hG.v558824 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.w519721 hle), fun a => (h₂ a).trans (hG.w519721 hle)⟩

end v100803

end w439130.w250134
