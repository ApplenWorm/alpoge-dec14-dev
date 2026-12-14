module
public import P.M25431
public import P.M85243
public import P.M04396
public import P.M08298
public import P.M89781
public import P.M03621
public import P.M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w493791

open w883580 w357961 w357961.w080701 w903466 w920300 w920300.v477383

variable {w : w178017} {sc : w816080} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' w856897 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w611564 {Γ Δ : Type} {A : w131897 → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : v050344 (fun o => f (A o)) y) :
    v050344 A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem w222152 {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : w131897 → ∀ α, Γ α) (hA : w369767 A) (u : τ → w.A.M.F)
    (hu : ∀ α, v050344 (fun o => A o α) (u α) ∧ (u α).v463997 = 0) :
    w381257 Finset.univ u =
      w381257 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ w381257 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570)
    ((w834876 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨w518011 (hu α).2, (hu α).1⟩)
  rw [w209780.w909269 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact w534608 w209780 (u := u ∘ e.symm) (fun s => hmem _)

theorem w027242 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)) (Z : w131897 → w636875.w441683 N ch q q')
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
        (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z =
      w381257 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((w834876 (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, w369767 (X' k) := fun k => w369767.comp (w369767.comp (hc k) w650351) w650351
  have hX₁ : ∀ k, w369767 (X₁ k) := fun k => w369767.comp (hc k) w668252
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := w222152 e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨w611564 (fun t : ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).tow889322.fix _ (hX' k)), (ζ' k.1 h).tow889322.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨w611564 (fun t : ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show w381257 Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322.Y (fun o => (Z o).1 k)) ⊞₂
      w381257 Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end w920300.w493791
