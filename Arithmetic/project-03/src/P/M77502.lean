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
    w597304 I E (w445076 Z.F) := fun s s' hs hs' => w357961.w081485 Z.mass _ Z.F s s' hs hs'

theorem w525525.w084032 {F : Flat} (Z : w525525 F) (I : Finset w656522) (E : Finset ℝ) :
    w700316 I E (w445076 Z.F) := fun x β hx => by
  refine (w694990 Z.F _).trans ((w933597 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [w260951.w211986 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem w903411 (J : w473935 w656522)
    (h : ∀ (I : Finset w656522) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → w473935 w656522,
      (∀ ℓ ∈ P, w079664 I E (Δ ℓ) J ℓ ∧ w597304 I E (Δ ℓ) ∧ w700316 I E (Δ ℓ)) ∧ w679511 I E J P Δ) :
    ∃ Δ, w988133 w142571.v887503 J Δ := by
  let U : Ultrafilter (Finset w656522 × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have w053006 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : w260951.w063742 U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (w053006 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (w053006 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ w767405 star using fun a : Finset w656522 × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, w260951.w156307 ex (fun ℓ hℓ => (w053006 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) w767405 star⟩

end w357961.v174784
