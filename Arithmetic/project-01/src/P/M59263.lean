module
public import P.M90199
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655

section w410055
variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  (w951798 σ σ g g' P P).1 hg h

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (w951798 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem w418337 {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem w843611 {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    v992012 (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  w418337 _ _ fun i _ => w586498 (w721313 i) hg

theorem w766518 (i : σ) (k : ℕ) : v992012 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (w721313 i) k

end w410055

section Elements
variable {G : ℕ → ℕ}

theorem w968506 {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, w586498 hb hg, he⟩

theorem w722959 (hR : v074912.v801307 G) (E : w198150) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, w854558 g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : v992012 g P) :
    w854558 (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, w002415 g, by simp, by simp⟩

theorem w634242 (hR : v074912.v801307 G) (E : w198150) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, w854558 g E.y (w l)) (hg : 1 ≤ g) : w854558 (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := w722959 hR E (fun l => w968506 (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (w843611 (ι := ι) hg)
  simpa using h

theorem w592472 (E : w198150) {g : ℕ} {x : E.K} (h : w854558 g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact w578199 (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end w439130.w364882.Order
