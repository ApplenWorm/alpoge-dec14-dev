import Mathlib

noncomputable section

namespace w439130.w902588.w647378.w453216

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def w193793 (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem w516706 (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (w193793 p T).comp (w193793 p S) = w193793 p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [w193793, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [w193793, hi]

theorem w002078 (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (w193793 p S) ≤ RingHom.ker (w193793 p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← w516706 p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem w992958 (p : ι → k) (S : Set ι) (i : ι) :
    w193793 p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [w193793, hi, MvPolynomial.algebraMap_eq]

theorem v572746 (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem w341872 (p : ι → k) (f : MvPolynomial ι k) :
    w193793 p Set.univ f = C (MvPolynomial.eval p f) := by
  have : w193793 p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [w193793, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem w895314 [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (w193793 p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have w424931 : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (w002078 p (hS j)) fun heq => ?_
    have w660186 : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (w193793 p (S (j + 1))) := by
      rw [RingHom.mem_ker, w992958]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (w193793 p (S j)) := by
      rw [RingHom.mem_ker, w992958]
      simpa [S] using v572746 (p (e.symm j)) (e.symm j)
    exact hout (heq.ge w660186)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using w424931 j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have w240064 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : w193793 p (S (Fintype.card ι)) f = 0 := hf
    rw [w240064, w341872] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end w439130.w902588.w647378.w453216
