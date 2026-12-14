module
public import P.M37235
public import P.M65939

@[expose] public section

noncomputable section
namespace w387988.w430892.w334195
open w439130.V.w618655 MvPolynomial w473788

theorem w088685 {E n : Type} [CommRing E] (τ : E →+* E) {V : Finset E} (hτ : ∀ t ∈ V, τ t = t)
    {q : MvPolynomial n E} (hq : ∀ α, q.coeff α ∈ V) : map τ q = q := by
  ext α
  rw [coeff_map, hτ _ (hq α)]

theorem w708855 {E L n : Type} [Field E] [Field L] [Algebra E L] {s : Finset (MvPolynomial n E)}
    {V : Finset E} (hV : ∀ q ∈ s, ∀ α, q.coeff α ∈ V) {b : n → L}
    (hs : ∀ (L' : Type) [Field L'] [Algebra E L'] (x : n → L'), (∀ q ∈ s, aeval x q = 0) ↔ w309589 E b x)
    (τ : E →+* E) (hτ : ∀ t ∈ V, τ t = t) (q : MvPolynomial n E) (hq : aeval b q = 0) :
    aeval b (map τ q) = 0 := by
  have e : ∀ p : MvPolynomial n E,
      @aeval E L n _ _ ((algebraMap E L).comp τ).toAlgebra b p = aeval b (map τ p) := fun p => by
    show eval₂ ((algebraMap E L).comp τ) b p = _
    rw [aeval_def, eval₂_map]
  have hb : ∀ p ∈ s, aeval b p = 0 := (hs L b).2 fun p hp => hp
  have h := (@hs L _ ((algebraMap E L).comp τ).toAlgebra b).1 fun p hp => by
    rw [e, w088685 τ hτ (hV p hp)]
    exact hb p hp
  rw [← e]
  exact h q hq

theorem w321208 {S : w192698} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.v294081 L} {x : Fin (S.r + 1) → L} (h : P.v753664 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := v294081.v753664.w660725 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩) h
  exact ⟨fun h0 => this.1 (fun _ => h0) (), fun h0 => this.2 (fun _ => h0) ()⟩

theorem w725027 {G : ℕ → ℕ} (w731079 : w527689 G) {S : w192698} {m : ℕ} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.v294081 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.w470033 m δ o b T) (hm : 2 * (S.r + 1) ≤ m) :
    ∃ V : Finset S.E, w943134 (G m) V ∧ ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
      ∀ x, x ∈ S.w213036 δ ↔ S.v089970 τ x ∈ S.w213036 δ := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨-, hb, hind, hsize⟩ := hδ
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ m := by
    have hT := T.card_le_univ
    simp only [Fintype.card_fin, Fintype.card_coe] at hT ⊢
    omega
  obtain ⟨V, s, hV, -, hs, w469651⟩ := w731079 m (Fin (S.r + 1)) T S.E L (fun t : T => b t) b hcard hind hsize
  have hK : ∀ σ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, σ t = t) → ∀ q, aeval b q = 0 →
      aeval b (map (σ : S.E →+* S.E) q) = 0 := fun σ hσ q hq =>
    w708855 (fun q hq => (hs q hq).2) w469651 (σ : S.E →+* S.E) (fun t ht => hσ t ht) q hq
  refine ⟨V, hV, fun τ hτ x => ?_⟩
  have hτ' : ∀ t ∈ V, τ.symm t = t := fun t ht => by
    rw [AlgEquiv.symm_apply_eq, hτ t ht]
  have hx := w364027.w640684 S τ x
  constructor
  · intro hl q e hq h0
    have h1 := hK τ.symm hτ' q ((w321208 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((w321208 hb (hq.map _)).2 h1)
    refine (w321208 hx hq).2 ?_
    rw [← w364027.w940604 S τ q, w364027.w887473, h2, map_zero]
  · intro hl q e hq h0
    have h1 := hK τ hτ q ((w321208 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((w321208 hb (hq.map _)).2 h1)
    rw [w321208 hx (hq.map _), w364027.w887473] at h2
    simpa using h2

end w387988.w430892.w334195
