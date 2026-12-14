module
public import P.M38405
public import P.M43778
public import P.M36704
public import P.M29730
public import P.M48884
public import P.M68239
public import P.M70580

noncomputable section
namespace w439130.w611278.Dual
open Module

namespace w282408

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem w085356 (m : w219925 L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : w144350 σ φ x = m.w484065 σ := by
  have hR := w539959 w168090
  have key : ∀ m' : w219925 L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.w484065 σ = m.w484065 σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, w691582, w882788, hc₂, w351291, heq⟩ := w249971 g L F m m'
    rw [hR g L F m n hmn hc₁ w691582 σ, hR g L F m' n' w882788 hc₂ w351291 σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← w691582, ← w351291, hφ, h₁]
  unfold w144350
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem w528202 (m : w219925 L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.w045900
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w950172 {x : Fin g → F} (hx : v359387 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have w129952 : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have w203463 : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (w129952 _) (w203463 i)

end w282408

open w282408 in
public theorem w864725 : w747796 := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, w528202 m⟩,
    fun σ => w085356 m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := w950172 hx
  obtain ⟨m, w734129, hcf⟩ := w992827 L F g S hS x φ
    (w135282.w416647 hx) hφ
  refine ⟨⟨m, hcf, w734129⟩, fun σ c hc => ?_⟩
  rw [w085356 m hcf w734129 σ, ← w338642 g L F m c hc σ]
  refine w085356 (m.smul c hc) ?_ w734129 σ
  simp [w219925.smul, hcf]

end w439130.w611278.Dual
