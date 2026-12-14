module

public import P.M52442
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M74183
public import P.M13756

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)
open w357961.w080701 (w369767 w904530)

namespace w357172

def w926686 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem w574832 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((w926686 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [w926686]

theorem w833769 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (w926686 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [w926686]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [w926686, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem w054745 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (v608917 p)} (hM : w012146 M) : w012146 (M * (w926686 i).map (Int.cast : ℤ → v608917 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (w080701.w702044 p) (w080701.w702044 p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (w080701.w702044 p) (w080701.w702044 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (w926686 i).map (Int.cast : ℤ → v608917 p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, w833769]
  rw [h]
  exact hM

theorem w101521 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (v608917 p)} {w : Matrix σ A (v608917 p)}
    (hL : w012146 L) (hw : w012146 w) : w012146 (L * w) := by
  let f : v608917 p →+* w080701.w702044 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end w357172

open w357172 in
theorem w864762 : w357172 := by
  intro w249014 p _ _ W n ζ ξ κ _ _ _ rule w727026 A σ I τ _ _ _ _ _ _ Z w L a w512847 hw hL
  classical
  obtain ⟨i, g, w557112, hg⟩ := w249014 p A σ w hw
  obtain ⟨V, w259312, -, -⟩ := rule.w215328 (B := Unit) Z Z w512847 w512847
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (v608917 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (v608917 p) := (w926686 i).map (Int.cast : ℤ → v608917 p)
  let Q : Matrix A (A ⊕ Unit) (v608917 p) := (w926686 (Function.Embedding.refl A)).map (Int.cast : ℤ → v608917 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, w557112]
  have w676923 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, w833769]
      simp [g', e, P, Matrix.mul_apply, w926686, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, w926686, (hg α).1]
  obtain ⟨-, w495259⟩ := w727026 g' hdet'
  obtain ⟨E, hE, w752278⟩ := w495259 (Sum.elim Z V) (fun j => L j * P) a w259312 fun j => w054745 i (hL j)
  have hsub : w369767 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (w904530 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := w752278 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have w745764 : (fun α ω => ∑ β, ((w926686 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact w574832 i (fun β => E β ω) α
  have w005286 : (fun ω α => ∑ β, ((w926686 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact w574832 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((w926686 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact w574832 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have w577773 : (fun ω l => ∑ β, ((w926686 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact w574832 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (w926686 i) (L j) (a j) hE (by rw [w005286]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (w926686 (Function.Embedding.refl A)) (L j * w) (a j) w259312
    (by rw [w577773]; exact w512847) (w101521 (hL j) hw)
  rw [w745764] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← w676923, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end w920300.w296662.w565755.v249888
