module
public import P.M01398
import P.M07332

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private lemma w861936 {p A : ℕ} {f g : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : w899367 p A f φ) (hg : w899367 p A g φ) : f = g := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((hf.2 τ).unique (hg.2 τ))

theorem w076961.w940981 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hL : w076961 t N A r b β n m R) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : MulAction SL(2, ℤ) ι) (f : ι → ℍ → ℂ)
      (γ : ι → ℕ → w012249 p) (c : Fin r → ι),
      (∀ i, f (c i) = b i) ∧ (∀ i, γ (c i) = β i) ∧ (∀ a, ∃ i, c i = a) ∧
      (∀ a, w899367 p A (f a) fun k => (γ a k : ℂ)) ∧
      (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) ∧
      ∀ (σ : w012249 p ≃+* w012249 p) (u : Equiv.Perm (Fin r)),
        (∀ i k, σ (β i k) = β (u i) k) →
        ∃ l : ι ≃ ι, (∀ a k, σ (γ a k) = γ (l a) k) ∧ ∀ i, l (c i) = c (u i) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have w480332 : ∀ i j, b i = b j ↔ β i = β j := by
    intro i j
    constructor
    · intro h
      have h' := w899367.v633342 (hL.expansion i) (by rw [h]; exact hL.expansion j)
      funext k
      exact Subtype.ext (congrFun h' k)
    · intro h
      apply w861936 (hL.expansion i)
      rw [h]
      exact hL.expansion j
  let S : Finset (ℍ → ℂ) := Finset.univ.image b
  let ι : Type := {f : ℍ → ℂ // f ∈ S}
  have mem : ∀ a : ι, ∃ i, b i = a.1 := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 a.2
    exact ⟨i, hi⟩
  let idx : ι → Fin r := fun a => (mem a).choose
  have hidx : ∀ a, b (idx a) = a.1 := fun a => (mem a).choose_spec
  let c : Fin r → ι := fun i => ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
  let γ : ι → ℕ → w012249 p := fun a => β (idx a)
  have w056674 : ∀ i, γ (c i) = β i := fun i => (w480332 _ _).1 (hidx (c i))
  have hmem : ∀ (g : SL(2, ℤ)) (a : ι), (fun τ => a.1 (g⁻¹ • τ)) ∈ S := by
    intro g a
    obtain ⟨i', hi'⟩ := hL.w201653 g⁻¹ (idx a)
    have h : (fun τ => a.1 (g⁻¹ • τ)) = b i' := by
      funext τ
      rw [← hi', hidx]
    rw [h]
    exact Finset.mem_image_of_mem b (Finset.mem_univ i')
  let act : MulAction SL(2, ℤ) ι :=
    { smul := fun g a => ⟨fun τ => a.1 (g⁻¹ • τ), hmem g a⟩
      one_smul := fun a => Subtype.ext <| by
        change (fun τ => a.1 ((1 : SL(2, ℤ))⁻¹ • τ)) = a.1
        funext τ
        rw [inv_one, one_smul]
      mul_smul := fun g h a => Subtype.ext <| by
        change (fun τ => a.1 ((g * h)⁻¹ • τ)) = fun τ => a.1 (h⁻¹ • g⁻¹ • τ)
        funext τ
        rw [_root_.mul_inv_rev, mul_smul] }
  refine ⟨ι, inferInstance, act, fun a => a.1, γ, c, fun i => rfl, w056674,
    fun a => ⟨idx a, Subtype.ext (hidx a)⟩, ?_, ?_, ?_⟩
  · intro a
    change w899367 p A a.1 fun k => (β (idx a) k : ℂ)
    rw [← hidx a]
    exact hL.expansion _
  · intro g a τ
    change a.1 (g⁻¹ • g • τ) = a.1 τ
    rw [inv_smul_smul]
  · intro σ u hσ
    have hu : ∀ i j, b i = b j → b (u i) = b (u j) := by
      intro i j h
      rw [w480332] at h ⊢
      funext k
      rw [← hσ, ← hσ, h]
    let l₀ : ι → ι := fun a => c (u (idx a))
    have hl₀ : Function.Injective l₀ := by
      intro a a' h
      have h1 : b (u (idx a)) = b (u (idx a')) := congrArg Subtype.val h
      rw [w480332] at h1
      apply Subtype.ext
      rw [← hidx a, ← hidx a', w480332]
      funext k
      apply σ.injective
      rw [hσ, hσ, h1]
    refine ⟨Equiv.ofBijective l₀ (Finite.injective_iff_bijective.1 hl₀), fun a k => ?_, fun i => ?_⟩
    · change σ (β (idx a) k) = γ (c (u (idx a))) k
      rw [w056674, hσ]
    · change c (u (idx (c i))) = c (u i)
      exact Subtype.ext (hu _ _ (hidx (c i)))

end w387988
