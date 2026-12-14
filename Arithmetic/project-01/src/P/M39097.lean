module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open KaehlerDifferential

namespace w340221

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma w993519 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] w993519

variable (g L K L' K') in
private def w994077 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j w573381 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [w573381]) hij }

variable (g L K L' K') in
private def w384997 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (w994077 g L K L' K')

private lemma w531525 (c : K) (x : Fin g → K) :
    w384997 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, w384997, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [w994077]

private lemma w061601 (φ : K) (x : Fin g → K) :
    w384997 g L K L' K' (v489398 L φ x) = v489398 L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  w531525 φ x

theorem v003874 {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, v489398 L (φ j) (x j) = 0) :
    ∑ j, v489398 L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (w384997 g L K L' K') h
  simpa [map_sum, w061601] using this

end w340221

public theorem w404179 : w589017 := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, v489398 L (φ j) (x j) = 0 →
      ∑ j, v489398 L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => w340221.v003874 (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, v489398 L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), v489398 L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [v489398, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have w713276 := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have w387345 : v489398 L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • v489398 L' 1 (ψ ∘ T) := by simp [v489398, smul_smul]
  rw [w387345] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right w713276
  rw [hc, hc0]
  simp [v489398]

end w439130.w611278.Dual
