module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]

variable (K L) in
private theorem w946851 (ψ : k →ₗ[F] F) :
    ∃ Ψ : L →ₗ[K] K, ∀ (c : k) (x : K), Ψ (c • algebraMap K L x) = ψ c • x := by
  have h : IsBaseChange K (IsScalarTower.toAlgHom F k L).toLinearMap := Algebra.IsPushout.out
  refine ⟨h.lift ((Algebra.linearMap F K).comp ψ), fun c x => ?_⟩
  have e : c • algebraMap K L x = x • (IsScalarTower.toAlgHom F k L).toLinearMap c := by
    simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    exact mul_comm _ _
  rw [e, LinearMap.map_smul, h.lift_eq, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul,
    Algebra.smul_def, mul_comm]

variable (K L) in
private theorem w674393 (ψ : k →ₗ[F] F) {ι : Type} {u : ι → K} {w : K} {s : Finset ι}
    {c : ι → k} (h : algebraMap K L w = ∑ i ∈ s, c i • algebraMap K L (u i)) :
    ∑ i ∈ s, ψ (c i) • u i = ψ 1 • w := by
  obtain ⟨Ψ, hΨ⟩ := w946851 K L ψ
  have e := congrArg Ψ h
  rw [← one_smul k (algebraMap K L w), hΨ, map_sum] at e
  simp only [hΨ] at e
  exact e.symm

variable (F K k L) in
theorem w521891 : ∃ (π : k →ₗ[F] F) (ρ : L →ₗ[K] K), π 1 = 1 ∧
    ∀ c : k, ρ (algebraMap k L c) = algebraMap F K (π c) := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F k))
  obtain ⟨ρ, hρ⟩ := w946851 K L π
  refine ⟨π, ρ, ?_, fun c => ?_⟩
  · simpa using LinearMap.congr_fun hπ 1
  · simpa [Algebra.smul_def] using hρ c 1

variable (k L) in
theorem w807277 {ι : Type} {u : ι → K} (hu : LinearIndependent F u) :
    LinearIndependent k fun i => algebraMap K L (u i) := by
  rw [linearIndependent_iff'] at hu ⊢
  intro s g hg i hi
  refine (Module.forall_dual_apply_eq_zero_iff F (g i)).mp fun ψ => ?_
  have h0 : algebraMap K L 0 = ∑ j ∈ s, g j • algebraMap K L (u j) := by rw [map_zero, hg]
  have e := w674393 K L ψ h0
  rw [smul_zero] at e
  exact hu s (fun j => ψ (g j)) e i hi

theorem w510378 {ι : Type} {u : ι → K} {w : K}
    (h : algebraMap K L w ∈ Submodule.span k (Set.range fun i => algebraMap K L (u i))) :
    w ∈ Submodule.span F (Set.range u) := by
  by_contra hw
  obtain ⟨φ, hφw, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hb : IsBaseChange k (IsScalarTower.toAlgHom F K L).toLinearMap :=
    (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout F K k L)).out
  have hΦ : ∀ x : K, hb.lift ((Algebra.linearMap F k).comp φ) (algebraMap K L x) =
      algebraMap F k (φ x) := fun x => hb.lift_eq _ x
  have hle : Submodule.span k (Set.range fun i => algebraMap K L (u i)) ≤
      LinearMap.ker (hb.lift ((Algebra.linearMap F k).comp φ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : φ (u i) ∈ (Submodule.span F (Set.range u)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hφ, Submodule.mem_bot] at hi
    simp [hΦ, hi]
  have e := hle h
  rw [LinearMap.mem_ker, hΦ] at e
  exact hφw ((FaithfulSMul.algebraMap_eq_zero_iff F k).mp e)

variable (F) in
theorem w886815 {ι : Type} {u : ι → K}
    (hu : LinearIndependent k fun i => algebraMap K L (u i)) {w : K} {s : Finset ι} {c : ι → k}
    (h : algebraMap K L w = ∑ i ∈ s, c i • algebraMap K L (u i)) {i : ι} (hi : i ∈ s) :
    c i ∈ Set.range (algebraMap F k) := by
  have huF : LinearIndependent F u := by
    rw [linearIndependent_iff'] at hu ⊢
    intro t a ha j hj
    have e : ∑ i ∈ t, algebraMap F k (a i) • algebraMap K L (u i) = 0 := by
      have := congrArg (algebraMap K L) ha
      simpa [map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using this
    simpa using hu t (fun i => algebraMap F k (a i)) e j hj
  by_contra hc
  have hc' : c i ∉ LinearMap.range (Algebra.linearMap F k) := by
    rintro ⟨a, ha⟩
    exact hc ⟨a, ha⟩
  obtain ⟨ψ, w363611, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc' inferInstance
  have h1 : ψ 1 = 0 := by
    have h1 : ψ 1 ∈ (LinearMap.range (Algebra.linearMap F k)).map ψ :=
      Submodule.mem_map_of_mem ⟨1, by rw [Algebra.linearMap_apply, map_one]⟩
    rwa [hψ, Submodule.mem_bot] at h1
  have e := w674393 K L ψ h
  rw [h1, zero_smul] at e
  exact w363611 ((linearIndependent_iff'.mp huF) s (fun j => ψ (c j)) e i hi)

end w439130.w250134
