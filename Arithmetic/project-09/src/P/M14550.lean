module
public import P.M05115

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open w439130.V w439130.V.w618655

namespace w930703

private theorem v713420 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem w840283 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : w854558 g (f ∘ y) (f x) ↔ w854558 g y x := by
  have w573381 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold w854558 w536890
  simp only [w573381, v713420, map_eq_zero_iff f hf]

theorem w631772 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : w693344 D' (f ∘ u) = f (w693344 D u) := by
  unfold w693344
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem w119534 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : w025731 D' (f ∘ τ) b (f u) = f (w025731 D τ b u) := by
  unfold w025731
  rw [map_div₀, ← w631772 f D D' hD, ← w631772 f D D' hD, Function.comp_update]

end w930703

open w930703 in
theorem w554096 : w949828 := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : w198150 := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have w049487 : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [w049487]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have w887369 : E'.w889322 g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (w840283 ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have w083319 : w693344 D' (ι ∘ τ) ≠ 0 := by
    rw [w631772 ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have w740289 : ∀ f ∈ gen (ι ∘ c), w854558 (G g) E'.y f →
      w391705 O strict (w025731 D' (ι ∘ τ) b f) f := by
    intro f hf w596599
    rw [w049487] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change w854558 _ (ι ∘ E.y) (ι f₀) at w596599
    change w391705 O strict (w025731 D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [w119534 ι D D' hD']
    exact hgen f₀ hf₀ ((w840283 ι hι _ E.y f₀).1 w596599)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO w887369 w083319 strict w740289 (ι x) halg
    ((w840283 ι hι g E.y x).2 hxs)
  rwa [w119534 ι D D' hD'] at key

end w439130.v262029.w374723.w192557
