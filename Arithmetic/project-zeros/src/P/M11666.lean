module

public import P.M63279
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w032252

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v468098.v717220

private theorem w771230 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : w131897 → Γ}
    {X : w131897 → Δ'} (f : Δ' → Δ) (h : w369767 (v908891 A X)) (hf : w369767 fun o => f (X o)) :
    w369767 (v908891 A fun o => f (X o)) := by
  rw [w250976] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem w382127 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : w131897 → Γ} {B : w131897 → Δ}
    (h : w369767 (v908891 A B)) : w369767 (v908891 B A) := by
  rw [w250976] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem w011626 {w : w178017} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : w131897 → Δ', w369767 X → w369767 fun o => f (X o)) (y' : w889322 w Δ')
    (hy : ∀ X : w131897 → Δ', w369767 X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X w611673 => ?_⟩
  have hX : w369767 X := (w250976.mp w611673).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (w771230 f w611673 (hf X hX))

private theorem w949305 {w : w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : w889322 w (Γ × Δ))
    (X : w131897 → Δ) :
    (w889322.proj y).Y X = (push (v477383.v663963 (Equiv.prodComm Δ Γ) (w357961.w080701.w546029 _) y)).Y X := by
  by_cases hU : ∃ U : w131897 → Γ, w369767 (v908891 X U)
  · rw [w889322.w636330 y hU.choose X (w382127 hU.choose_spec)]
    show _ = w085893 _ X
    unfold w085893
    rw [dite_eq_left hU]
    rfl
  · show w889322.w642889 y X = w085893 _ X
    unfold w889322.w642889 w085893
    have hC : ¬∃ C : w131897 → Γ, w369767 (v908891 C X) := fun ⟨C, hC⟩ => hU ⟨C, w382127 hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem w825290 {w : w178017} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (w856897 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (w856897 α)] (y : w889322 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : w889322 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le w481745 ξ y δ) :
    Le w481745 ξ (w918634 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ w014484 σ₁ σ₀ := by
    intro k; simp [w014484]
  have key : ∀ (C : w546849 N (w014484 σ₁ σ₀) q w856897) (K : w121170 N (w014484 σ₁ σ₀) q (w313276 q q'))
      (k : σ₁ × Fin N), w162626 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold w162626
    rw [dite_eq_right (hk k)]
  have h1 := w011626 h (w162626 N (w014484 σ₁ σ₀) q (w313276 q q') w856897)
    (w649529 N (w014484 σ₁ σ₀) q (w313276 q q') w856897)
    (y.v663963 (w162626 N (w014484 σ₁ σ₀) q (w313276 q q') w856897) (w649529 N _ q _ w856897)) (fun _ _ => rfl)
  have h2 := v455543 h1 ((w889322.w780036 (Γ := w546849 N (w014484 σ₁ σ₀) q w856897) ρ).v663963 Prod.fst
    (w612913 N (w014484 σ₁ σ₀) q (w313276 q q') w856897))
  have h3 := w854150 h2 (w357961.w080701.w546029
    (Equiv.prodComm (w121170 N (w014484 σ₁ σ₀) q (w313276 q q')) (w546849 N (w014484 σ₁ σ₀) q w856897)))
  have h4 := w892136
    (w643525 := fun (a : ∀ k, ZMod (Q k)) (K : w121170 N (w014484 σ₁ σ₀) q (w313276 q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [w481745, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := w011626 h4 (w967665 N (w014484 σ₁ σ₀) q (w313276 q q'))
    (w466073 N (w014484 σ₁ σ₀) q (w313276 q q')) (w918634 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y ρ)
    (fun X _ => w949305 _ _)
  convert h5 using 1
  funext a d k
  simp only [w481745, w967665]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [w686745, w014484] using hl

end w920300.v468098.w032252
