import P.M52665
import P.M76406

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Z.w117227
open Matrix MvPolynomial Filter Topology w581521.H
open w810138.F (w340002 v343061)
open w228282 (w978083)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem w201548 (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem w436465 : w978083 K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [w201548] using h _ (w228282.w919769.v109832.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := w228282.w919769.v109832.1 hP
    simpa only [w201548] using h Q
theorem w606434 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : w978083 K 𝒰 x ξ)
include h
theorem w230990 (π : κ' → κ) : w978083 K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := w436465.2 fun Q => by
  simpa only [aeval_rename] using w436465.1 h (rename π Q)
theorem w951696 (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((w606434 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((w436465.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem w428646 (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((w606434 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((w436465.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem w924825 (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := w436465.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem w214809 (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : w978083 K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end w581521.Z.w117227
