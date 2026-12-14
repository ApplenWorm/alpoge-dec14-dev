module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open Set

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w188650 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := hx
  by_contra h
  have hi := (hy.option_iff_transcendental x).2 h
  refine hH (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_)
  refine hi ?_
  rw [map_zero, map_zero, ← hz]
  exact MvPolynomial.aeval_map_algebraMap ℚ _ H

private theorem w630196 {G : ℕ → ℕ} (w531083 : v074912.v834387 G)
    (E : w198150) {σ : Type} [Fintype σ] {y' : σ → E.K} (hy' : IsTranscendenceBasis ℚ y') {g : ℕ}
    (hτ : Fintype.card E.τ ≤ g) (hσ : Fintype.card σ + 1 ≤ g) (hs : ∀ k, w854558 g E.y (y' k))
    {x : E.K} (hx : w854558 g E.y x) : w854558 (G g) y' x := by
  refine w531083 E g (Option σ) (fun o => o.elim x y') ⟨hτ, by simpa using hσ, ?_⟩ ?_
  · rintro (_ | k)
    exacts [hx, hs k]
  · rw [hy'.1.option_iff_transcendental]
    exact fun h => h (hy'.isAlgebraic.isAlgebraic x)

private theorem w994011 {g : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : v686540 g X y c w) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (Sum.elim c X.T))) X.K := by
  refine ⟨fun a => ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff]
  have hle : (Algebra.adjoin X.κ (range X.T)).restrictScalars ℚ ≤
      (gen (Sum.elim c X.T)).toSubalgebra := by
    intro b hb
    replace hb : b ∈ Algebra.adjoin X.κ (range X.T) := hb
    change b ∈ gen (Sum.elim c X.T)
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r =>
      have hr : (r : X.K) ∈ gen c := hS.base ▸ r.2
      exact IntermediateField.adjoin.mono ℚ (range c) (range (Sum.elim c X.T))
        (fun _ ⟨j, hj⟩ => ⟨.inl j, hj⟩) hr
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  exact (X.basis.isAlgebraic.isAlgebraic a).tower_top_of_subalgebra_le hle

theorem w253166 : w387619 := by
  classical
  intro G G' hG hL g X τ γ ι _ _ _ y c w D hS w058356 w432260 x hx
  obtain ⟨hAdd, -, w531083, -, -, -, -, w188932, -⟩ := hL
  have := w994011 hS
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range (Sum.elim c X.T))
  have : Fintype t := ((finite_range _).subset w082701).fintype
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E' : w198150 := { K := X.K, τ := t, y := Subtype.val, indep := ht.1 }
  have ht' : IsTranscendenceBasis ℚ E'.y := ht
  have hsize : ∀ k : E'.τ, w854558 g y (E'.y k) ∧ w854558 g y (D (E'.y k)) := by
    rintro ⟨_, hk⟩
    obtain ⟨j | i, rfl⟩ := w082701 hk
    exacts [⟨hS.size.1 j, w058356 j⟩, ⟨hS.size.2.2 i, w432260 i⟩]
  have hy : IsTranscendenceBasis ℚ E.y := hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 <|
    (ht'.isAlgebraic_iff (S := Algebra.adjoin ℚ (range y))).2 fun k =>
      w592472 hS.indep (hsize k).1
  have hct : Fintype.card E'.τ ≤ g := by
    have := Fintype.card_le_of_injective (fun k : E'.τ => (w082701 k.2).choose) fun k l h =>
      Subtype.ext ((w082701 k.2).choose_spec.symm.trans
        ((congrArg (Sum.elim c X.T) h).trans (w082701 l.2).choose_spec))
    have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  have hτ : Fintype.card E.τ ≤ g := by have := hS.card_le; exact (by omega : Fintype.card τ ≤ g)
  have h₀ := w188650 hG.1 g
  have h₁ := w188650 hG.1 (G g)
  have h₂ := w188650 hG.1 (G (G g))
  have h₃ := w188650 hG.1 (G (G (G g)))
  have hbasis : ∀ {u}, w854558 (G g) y u → w854558 (G (G g)) E'.y u := fun hu =>
    w630196 w531083 E ht' (by omega) (by omega)
      (fun k => w968506 (by omega) (hsize k).1) hu
  have w252782 : w854558 (G (G (G g))) E'.y (D x) :=
    w188932 E' (G (G g)) D x
      ⟨by omega, by omega, fun k => hbasis (w968506 (by omega) (hsize k).2)⟩
      (hbasis (w968506 (by omega) hx))
  refine w968506 ?_ (w630196 w531083 E' hy (by omega) (by omega)
    (fun i => w968506 (by omega) (hbasis ((hAdd E g x x hx hx).2.2.2.2.1 i))) w252782)
  exact (hG.1.1.monotone_iterate_of_le_map (by omega) (by norm_num : 4 ≤ 99)).trans (hG.2 g)

end w439130.V.w618655.Field
