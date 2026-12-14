module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module w439130.V.w972680
open Fintype (card)

namespace w387619

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem w950963 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, w854558 g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => w592472 hy (hbs i)

theorem w394141 {G : ℕ → ℕ} (hD : v074912.v834387 G) (E : w198150) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : w854558 g E.y t) (hbs : ∀ i, w854558 g E.y (b i)) : w854558 (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem v059528 (X : v386368) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have w264725 : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have w428092 : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [w428092, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, w264725 z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ w095346 using fun z : t => w082701 z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← w095346 a, ← w095346 a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← w095346 (e.symm k)]

end w387619

open w387619 in
theorem w253166 : w387619 := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS w058356 w432260 x hx
  obtain ⟨w571516, -, w531083, -, -, -, -, w188932, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have w846333 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := v059528 X c hS.base
  have hcard := hS.card_le
  let E₀ : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : w198150 := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := w846333 g
  have h₂ := w846333 (G g)
  have h₃ := w846333 (G (G g))
  have hbs : ∀ i, w854558 g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, w854558 (G g) y (y i) := fun i => (w571516 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, w854558 (G g) y t → w854558 (G (G g)) E₁.y t := fun t ht =>
    w394141 w531083 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => w968506 (by omega) (hbs i)
  have w252782 : w854558 (G (G (G g))) E₁.y (D x) := by
    refine w188932 E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (w968506 (by omega) hx))
    rintro (i | k)
    exacts [up _ (w968506 (by omega) (w432260 i)), up _ (w968506 (by omega) (w058356 (j k)))]
  have w310462 : IsTranscendenceBasis ℚ y := w950963 hS.indep hb hbs
  have w266882 : w854558 (G (G (G (G g)))) y (D x) :=
    w394141 w531083 E₁ w310462 (by omega) (by omega) w252782 fun i => w968506 (by omega) (up _ (hy i))
  refine w968506 ?_ w266882
  have w759487 : id ≤ G := fun n => by have := w846333 n; simp only [id]; omega
  have w343410 := Function.id_le_iterate_of_id_le w759487 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at w343410
  exact w343410.trans (hG' g)

end w439130.V.w618655.Field
