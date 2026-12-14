module

public import P.M78387
public import P.M43915
public import P.M08298

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v717220

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def w014484 (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def w313276 (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance w850191 {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (w313276 q q' α) := by
  cases α <;> simp only [w313276, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def w463641 (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (w686745 N (w014484 σ₁ σ₀) q (w313276 q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem w059623 {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem w482246 (i : σ₁) (l : Fin N) :
    w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [w686745, w014484]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem w630703 (i : σ₀) (l : Fin N) :
    w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inr i, l) = q' i := by
  simp [w686745, w014484, w313276]

private def w492043 (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (w686745 N (w014484 σ₁ σ₀) q (w313276 q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def w082056 :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (w686745 N (w014484 σ₁ σ₀) q (w313276 q q') k) where
  toFun := w463641 N q q'
  invFun := w492043 N q q'
  left_inv p := Prod.ext (funext fun k => w059623 (w482246 N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => w059623 (w630703 N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact w059623 (w482246 N q q' i l) (b (Sum.inl i, l))
    · exact w059623 (w630703 N q q' i l) (b (Sum.inr i, l))

theorem w105186 : v527728 (w463641 N q q') :=
  w357961.w080701.w546029 (w082056 N q q')

def w505920 {w : w178017} (w856897 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (w856897 α)]
    (y : w889322 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    w889322 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (v663963 (w463641 N q q') (w105186 N q q')
    (w918634 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y ρ))

variable {N}

def w282623 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def w481745 {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end w920300.v468098.v717220
