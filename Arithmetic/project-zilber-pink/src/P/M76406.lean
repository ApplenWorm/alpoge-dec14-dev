import P.M33457
import P.M23307

set_option autoImplicit false
noncomputable section
namespace w581521.Z
open MvPolynomial Filter Topology
open w810138.F (w340002 w071643)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma w853200 : y ∈ w249891 η ↔ ∀ Q : MvPolynomial κ w340002, aeval η Q = 0 → aeval y Q = 0 := by
  rw [w249891, w071643, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨w228282.w919769.v109832.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := w228282.w919769.v109832.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma w748587 : η ∈ w249891 η := w853200.2 fun _ => id
lemma w045421 (π : κ' → κ) (h : y ∈ w249891 η) : y ∘ π ∈ w249891 (η ∘ π) := w853200.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact w853200.1 h _ e
lemma w621369 (h : y ∈ w249891 η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap w340002] at e ⊢
  exact w853200.1 h _ e
lemma w642866 {P : MvPolynomial κ ℂ} (h : y ∈ w249891 η) (e : eval y P ≠ 0) : P ∉ w071643 w340002 η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : w779472 s → κ → ℂ} {w : w779472 s}
lemma w380327.ev (h : w380327 η I β w) : ∀ᶠ w' in 𝓝 w, w380327 η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma w380327.v584265 (h : w380327 η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ w249891 η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma w380327.comp (π : κ' → κ) {I' : Fin s → κ'} (h : w380327 η (π ∘ I') β w) : w380327 (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨w045421 π a.1, a.2⟩⟩
lemma w380327.congr (h : w380327 η I β w) (e : β =ᶠ[𝓝 w] β') : w380327 η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : w779472 s → Fin s → w779472 s} {f f' : w779472 s → ℂ}
lemma w818273 (e : f =ᶠ[𝓝 w] f') : ∀ l, w080424 A l f =ᶠ[𝓝 w] w080424 A l f'
  | [] => e
  | a :: l => (w818273 e l).fderiv.mono fun p h => congrArg (fun T : w779472 s →L[ℂ] ℂ => T (A p a)) h
lemma v579169.congr {i : ℕ} {x : ℝ} (h : v579169 A i f w x) (e : f =ᶠ[𝓝 w] f') : v579169 A i f' w x := fun l hl =>
  (w818273 e l).self_of_nhds ▸ h l hl
lemma w072504 {i : ℕ} {g g' : v327689 s i → w779472 s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : v778588 A g w = v778588 A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (w818273 (e μ) _).self_of_nhds)
lemma w247579 (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (w080424 A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (w779472 s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (w247579 a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma w562743 {i : ℕ} {g : v327689 s i → w779472 s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (v778588 A g) w := by
  unfold v778588
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => w247579 a (h _) _)

end w581521.Z
