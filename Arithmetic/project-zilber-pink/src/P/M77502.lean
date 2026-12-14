module

public import P.M30288
import P.M21999
import P.M47178
import P.M76109

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

theorem w525525.w081485 {F : Flat} (Z : w525525 F) (I : Finset w656522) (E : Finset ℝ) :
    w597304 I E (w445076 Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact w357961.w081485 Z.mass _ Z.F

theorem w525525.w084032 {F : Flat} (Z : w525525 F) (I : Finset w656522) (E : Finset ℝ) :
    w700316 I E (w445076 Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [w694990]
  refine (w933597 Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [w260951.w211986 Z.normal (hx _).1 (hx _).2.1]

theorem w903411 (J : w473935 w656522)
    (h : ∀ (I : Finset w656522) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → w473935 w656522,
      (∀ ℓ ∈ P, w079664 I E (Δ ℓ) J ℓ ∧ w597304 I E (Δ ℓ) ∧ w700316 I E (Δ ℓ)) ∧ w679511 I E J P Δ) :
    ∃ Δ, w988133 w142571.v887503 J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset w656522 × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset w656522 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, w260951.w156307 (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end w357961.v174784
