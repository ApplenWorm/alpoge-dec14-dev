module
public import P.M00728
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750
open w439130.V.w564828.w772755 (v333374)
open Fintype (card)

private theorem w586498 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hgh : g ≤ h) : v992012 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : w854558 g y x) (hgh : g ≤ h) : w854558 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 hb hgh, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    w854558 h y 0 := by
  refine ⟨X none, X_ne_zero _, w586498 ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev w328027 (X : w289150) (hX : AlgebraicIndependent ℚ X.y) : w198150 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem w081309 {G : ℕ → ℕ} (hD : v074912.v687292 G) (X : w289150) {g h : ℕ}
    (hX : X.v074912 g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, w854558 g X.y (D (X.T i))) {x : X.K} (hx : w854558 h X.y x) :
    w854558 (G h) X.y (D x) := by
  have hS : v686540 g X.tov386368 X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (w328027 X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show w854558 h X.y (D (X.y (.inl k)))
    simp only [w289150.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact w568469 _ (hpos.trans (hcard.trans hgh))
  | inr i => exact w968506 (hT i) hgh

private theorem w989769 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    v333374 u x = u 0 (v333374 (fun j => u j.succ) x) := by
  simp only [v333374, List.ofFn_succ, List.prod_cons]
  rfl

private theorem w979151 {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : v333374 u x = x := by
  simp [v333374]

private theorem w397270 {G : ℕ → ℕ} (hG : w767388 G) (hD : v074912.v687292 G) (X : w289150) {g : ℕ}
    (hX : X.v074912 g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, w854558 g X.y (u a (X.T i))) →
        w854558 g X.y x → w854558 (G^[n] g) X.y (v333374 u x)
  | 0, u, x, _, hx => by
    rw [w979151]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [w989769, Function.iterate_succ_apply']
    exact w081309 hD X hX (hG.w016201 n g) (u 0) (hu 0).1 (hu 0).2
      (w397270 hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem w665572 : w553378 := by
  intro G G' w513829 hL X g m u x hX hm hu hx
  have hD : v074912.v687292 G := hL.2.2.2.2.2.2.2.1
  refine w968506 (w397270 w513829.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ w126701 G g := w513829.1.w519721 (hm.trans (w513829.1.w016201 99 g))
    _ ≤ G' g := w513829.2 g

end w439130.V.w214750.w772755
