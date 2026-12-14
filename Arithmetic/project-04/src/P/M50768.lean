module
public import P.M28044

@[expose] public section

noncomputable section

namespace w387988.w875162

namespace w009347

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def w274079 (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | w884518 Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu w573381 => ⟨hu.1.add w573381.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, w573381.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def w406510 (N : ℕ) : w274079 Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem w244875 (hz : w142919) {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) (N : ℕ) :
    Function.Injective (w406510 Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem w960733 (hz : w142919) {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) (N : ℕ) :
    Module.rank ℂ (w274079 Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (w406510 Λ η N).rank_le_of_injective (w244875 Λ η hz hθ N)


def v227210 (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem w825745 {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (w573381 : Differentiable ℂ v) :
    v227210 u v ∈ w112260 := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (w573381.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem w568342 {N N' : ℕ} {u v : ℂ → ℂ} (hu : w884518 Λ η N u) (w573381 : w884518 Λ η N' v) :
    w884518 Λ η (N + N') (u * v) := ⟨hu.1.mul w573381.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, w573381.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem w982579 {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ v124024 Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : w884518 Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ w274079 Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, w573381, rfl⟩ := hf
    fin_cases i
    · convert (w274079 Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (w274079 Λ η N).smul_mem (u (z 0)) w573381 using 1
      ext t
      simp
  | zero => exact (w274079 Λ η N).zero_mem
  | add f g _ _ hf hg => exact (w274079 Λ η N).add_mem hf hg
  | smul c f _ hf => exact (w274079 Λ η N).smul_mem c hf

theorem w236577 (N : ℕ) : v124024 Λ η N ≤ Subalgebra.toSubmodule w112260 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, w573381, rfl⟩
  exact w825745 hu.1 w573381.1

theorem w119491 (N N' : ℕ) : v124024 Λ η N * v124024 Λ η N' ≤ v124024 Λ η (N + N') := by
  rw [v124024, v124024, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, w573381, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', w568342 Λ η hu hu', w568342 Λ η w573381 hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def v069138 (N : ℕ) : w274079 Λ η N →ₗ[ℂ] w274079 Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => v227210 u v) (fun u u' v => by ext z; simp [v227210, add_mul])
    (fun c u v => by ext z; simp [v227210, mul_assoc]) (fun u v v' => by ext z; simp [v227210, mul_add])
    (fun c u v => by ext z; simp [v227210]; ring)

theorem w990239 (N : ℕ) :
    v124024 Λ η N ≤ LinearMap.range (TensorProduct.lift (v069138 Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, w573381, rfl⟩
  exact ⟨(⟨u, hu⟩ : w274079 Λ η N) ⊗ₜ (⟨v, w573381⟩ : w274079 Λ η N), by simp [v069138]; rfl⟩

theorem w466000 (hz : w142919) {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) (N : ℕ) :
    Module.rank ℂ (v124024 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := w960733 Λ η hz hθ N
  calc Module.rank ℂ (v124024 Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (v069138 Λ η N))) :=
        Submodule.rank_mono (w990239 Λ η N)
    _ ≤ Module.rank ℂ (w274079 Λ η N ⊗[ℂ] w274079 Λ η N) := rank_range_le _
    _ = Module.rank ℂ (w274079 Λ η N) * Module.rank ℂ (w274079 Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end w009347

theorem w049546 : w009347 := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨w009347.w236577 Λ η N hf, w009347.w982579 Λ η hf⟩,
    w009347.w119491 Λ η N, w009347.w466000 Λ η hz hθ N⟩

end w387988.w875162
