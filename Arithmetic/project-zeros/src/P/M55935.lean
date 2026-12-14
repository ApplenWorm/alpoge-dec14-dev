module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M74183
public import P.M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w990386

variable {p : ℕ} [Fact p.Prime]

theorem w517104 {L : Type*} [w694147 L] {x y : w560912 L} (h : ∀ ε > 0, w623087 x y ε) : x = y := by
  have le : ∀ {x y : w560912 L}, (∀ ε > 0, w623087 x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact w560912.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem w142793 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → w131897 → ZMod q}
    (hE : w369767 fun ω α => E α ω) (i : τ ↪ σ) : w369767 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (w080701.w904530 f hf)

theorem w145963 {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (v608917 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : w012146 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (w080701.w702044 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold w012146
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end w990386

open w990386 in
theorem w267310 : w990386 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a w512847 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let w298886 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (v608917 p) := fun b => match b with
    | false => (1 : Matrix σ σ (v608917 p))
    | true => S.map (Int.cast : ℤ → v608917 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have w410939 : w012146 (S.map (Int.cast : ℤ → v608917 p)) := w145963 i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have w867806 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], w012146 (1 : Matrix ρ ρ (v608917 p)) := fun {ρ} _ _ =>
    w145963 (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, w305471⟩ := tr Z w L b w512847 hw fun b => by cases b; exacts [w867806, w410939]
  have w952469 : w369767 fun ω k => E (i k) ω := w142793 hE i
  have w002935 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : w369767 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert w952469 using 3 with ω k
    exact congrFun (congrFun w002935 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (v608917 p)) a' hE hU w867806
  rw [w002935, rule.base _ a' w952469, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have w527294 : S.map (Int.cast : ℤ → v608917 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine w517104 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := w305471 (ε / 2) (half_pos hε)
  have h0 : w623087 (w169362 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : w623087 (w169362 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → v608917 p)) a' := sub.trans pulled
    rw [e, ← w527294]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end w920300.w296662.w565755.v249888
