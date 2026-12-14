module
public import P.M51105
public import P.M94214
public import P.M61191

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w381165 {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using w439130.V.w159965.w233863 v (fun o : Option κ => o.elim 1 b) none

private theorem w487564 {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (w381165 v b) fun i =>
    w439130.V.w159965.w233863 v (fun o : Option κ => o.elim 1 b) (some i)

theorem w240140 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, v992012 S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have w313712 : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := w439130.V.w159965.w961442 (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) w313712 (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => w487564 v Q b _ fun j _R hR w457901 => by
      simpa [mul_pow] using w908925 v (hQ j) b hR w457901)
    (fun v w573381 => (w487564 (S := S) v Q b 1 fun j _R hR w457901 => by
      simpa using w843095 v
        (AdmissibleAbsValues.isNonarchimedean v w573381) (hQ j) b hR w457901).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have w481510 : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, w481510, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end w387988.w607049.w782690
