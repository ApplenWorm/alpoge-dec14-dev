module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.w251255

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Extend
variable (inc : W →ₗ[K] V) (pr : V →ₗ[K] W)

def w566495 (f : W →ₗ[K] W) : V →ₗ[K] V := LinearMap.id + inc ∘ₗ (f - LinearMap.id) ∘ₗ pr

theorem w472848 (f : W →ₗ[K] W) (v : V) : w566495 inc pr f v = v + inc (f (pr v) - pr v) := rfl

variable {inc pr}

theorem w689540 (h : ∀ w, pr (inc w) = w) (f : W →ₗ[K] W) (v : V) :
    pr (w566495 inc pr f v) = f (pr v) := by
  rw [w472848, map_add, h]
  abel

theorem w888638 (h : ∀ w, pr (inc w) = w) (f g : W →ₗ[K] W) (v : V) :
    w566495 inc pr f (w566495 inc pr g v) = w566495 inc pr (f ∘ₗ g) v := by
  rw [w472848 inc pr f, w689540 h, w472848, w472848, LinearMap.comp_apply,
    map_sub, map_sub, map_sub]
  abel

theorem w541699 (h : ∀ w, pr (inc w) = w) :
    ∃ ρ : (W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v + inc (g (pr v) - pr v) := by
  have hinv : ∀ g : W ≃ₗ[K] W, ∀ v,
      w566495 inc pr g.toLinearMap (w566495 inc pr g.symm.toLinearMap v) = v := fun g v => by
    rw [w888638 h, w472848]
    simp
  let E : (W ≃ₗ[K] W) → (V ≃ₗ[K] V) := fun g =>
    LinearEquiv.ofLinearMap (w566495 inc pr g.toLinearMap) (w566495 inc pr g.symm.toLinearMap)
      (LinearMap.ext (hinv g)) (LinearMap.ext (hinv g.symm))
  refine ⟨MonoidHom.mk' E fun f g => LinearEquiv.ext fun v => ?_, fun g v => rfl⟩
  exact (w888638 h f.toLinearMap g.toLinearMap v).symm

end Extend

section Frames
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem w314933 (v w : ι → V) (φ ψ : ι → Module.Dual K V)
    (w103759 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (w692660 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (w536362 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f : V →ₗ[K] V := LinearMap.id - ∑ i, (φ i - ψ i).smulRight (v i - w i)
  have hf : ∀ x, f x = x - ∑ i, (φ i x - ψ i x) • (v i - w i) := fun x => by
    simp [f, LinearMap.sum_apply]
  have hφ : ∀ i x, φ i (f x) = ψ i x := fun i x => by
    simp [hf, w103759, hφw]
  have hψ : ∀ i x, ψ i (f x) = φ i x := fun i x => by
    simp [hf, w536362, w692660]
  have hinv : Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp only [hφ, hψ]
    rw [hf x, sub_sub, ← Finset.sum_add_distrib]
    simp [← add_smul]
  refine ⟨LinearEquiv.ofInvolutive f hinv, fun i => ?_, fun i x => hφ i x, fun x h₁ h₂ => ?_⟩
  · change f (v i) = w i
    simp [hf, w103759, w536362]
  · change f x = x
    simp [hf, h₁, h₂]

omit [Fintype ι] in
theorem w340495 (v : ι → V) (w573381 : LinearIndependent K v) :
    ∃ φ : ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 w573381)
  refine ⟨fun i => Finsupp.lapply i ∘ₗ L, fun i j => ?_⟩
  have := LinearMap.congr_fun hL (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
  simp [this, Finsupp.single_apply, eq_comm]

theorem w306080 (φ : ι → Module.Dual K V) (hφ : LinearIndependent K φ) :
    ∃ v : ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hsurj : LinearMap.range (LinearMap.pi φ) = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
    have hsum : ∑ i, f (Pi.single i 1) • φ i = 0 := by
      ext x
      have hx : f (LinearMap.pi φ x) = 0 := hf ⟨x, rfl⟩
      rw [← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at hx
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul]
      simp
    refine w029106 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hsum i
  choose v w573381 using fun j => LinearMap.range_eq_top.1 hsurj (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congrFun (w573381 j) i⟩

end Frames

end w357961.w080701.w251255
