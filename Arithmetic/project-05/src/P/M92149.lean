module
public import P.M04444

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

structure w569693 (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (w762873 w')^[Fintype.card ι] m₀
  w400744 : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : w991101 T ρ x
  bounded : ∀ i ∉ T, v992012 m (ρ i)
  w958032 : ¬ w536890 (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  w306196 : gen w = ⊤
  spec : w440010 w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, w854558 (G m) (fun t : T => w t) (w i)

attribute [instance] w569693.field w569693.charZero

private theorem w554888 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : w991101 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro w557112
  obtain ⟨v, w573381, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun w975856 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply w573381
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem w681997 {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.w728494) (hgen : Field.w955944) (htan : Field.w116457)
    (w468319 : v074912.v961944 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : w991101 T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, v992012 m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (w569693 G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, w254762, hb, w028350, hex⟩ := w192549 hx hρ w'
  obtain ⟨K, _, _, w, w094539, hspec, hrel, hind⟩ := hlift ι F T ρ x w254762
  have hw : w991101 T ρ w := hgen ι K F T ρ w x hspec hrel w254762
  have w764905 : id ≤ w762873 w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (w762873 w')^[j] m₀ := Function.id_le_iterate_of_id_le w764905 j m₀
  have w226098 : (w762873 w')^[j] m₀ ≤ (w762873 w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le w764905 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have w107972 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have w170351 (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have w728969 : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact w094539
  have w881007 (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [w107972]; exact hrel i i.2
  have w557112 : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert w554888 hw using 3
    ext i j
    simp only [ρ', w170351, w107972]
    simp [e]
  have w105903 : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨w107538, w370669⟩ := htan T {l // l ∉ T} K ρ' x' w728969 w881007 w557112 w105903
  exact ⟨⟨T, ρ, (w762873 w')^[j] m₀, w226098, hm₀, hT, w028350, w254762, hb, hex, K, w, w094539, hspec,
    hrel, hind, w107538, w370669.2.2.1, fun l => w468319 _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end w618655

end w387988.w607049
