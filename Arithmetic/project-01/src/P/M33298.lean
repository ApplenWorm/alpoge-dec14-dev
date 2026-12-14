import P.M49028

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w848554

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem w968919 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : w300491 p κ S) (G : v129527 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem w436065 (h₂ : w838964) (f : ι → ι') (e : κ → κ') (r : w300491 p κ (v129527 K fun _ : ι => n))
    (r' : w300491 p κ' (v129527 K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (w385978 K n f).toRingHom (r i))
    (G : v129527 K fun _ : κ => n) :
    w385978 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (w385978 K n e G) := by
  rw [h₂ p K (v129527 K fun _ : ι' => n) κ κ' n e r' G, w968919]
  have w795422 : (fun i => r' (e i)) = fun i => WittVector.map (w385978 K n f).toRingHom (r i) := funext hr
  rw [w795422]

end w848554

open w848554 in
theorem w738128 (h₁ : w181620) (h₂ : w838964) : w848554 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨w415612, w649543⟩ := hG
  refine ⟨w385978 K n e G, ⟨?_, ?_⟩, (w436065 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, w415612, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, w649543, rfl⟩
    rw [one_mul] at h
    have hmono : w271546 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold w271546
      exact restrictSupport_mono K fun a (ha : v957260 p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end w439130.w906888.w735106.v105787
