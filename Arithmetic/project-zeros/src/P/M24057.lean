module

public import P.M00513
public import P.M48366
public import P.M63341

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w798822

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

theorem w017083 {Γ : Type} [Fintype Γ] {Θ : Type} (X : w131897 → Γ) (hX : w369767 X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, w062227 𝒦 ∧ ∀ i, w851296 w.A.tow058570 (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → v973332 v642603 := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).w662836 I := by
    intro i
    rw [v973332.w662836, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have w006465 : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, w209780, hmem⟩ := w440328 w.A.tow058570 hon anti w006465
  exact ⟨𝒦, w209780, fun i => hmem i⟩

end w920300.v173046.w798822
