module

public import P.M59365
public import P.M40893
import P.M58202

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w528406

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w690412 {I A : Finset v642603} {y : w.A.M.F} (hy : w964890 I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset v642603) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, v747052.v968609 (w127576 w142571.v818032 w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨w847787, u0, w579870, -, hw0⟩ := w357961.w080701.w631616 y hε
  obtain ⟨σ, hσ1, -, w243059, hfix⟩ := w357961.v970255 (w847787 \ I) (A ∪ I)
  have w240261 : ∀ n, w855532.size (σ n) = w855532.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have w994600 : Renaming (w225091.w534083 σ w240261) ((w847787 \ I) ∪ (w847787 \ I).image σ) :=
    w225091.w345822 w240261 (fun n hn => hfix n hn)
  let g : w080701.w328301 := ⟨w225091.w534083 σ w240261, _, w994600⟩
  have w084702 : Disjoint I ((w847787 \ I) ∪ (w847787 \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (w243059.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ w994600 w084702
  refine ⟨w847787.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := w579870
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases w438260 : m ∈ I
    · have hm' : m ∉ (w847787 \ I).image σ := fun w512139 =>
        Finset.disjoint_left.1 w243059 w512139 (by simp [w438260])
      have : σ m = m := hfix m (by simp [w438260, hm'])
      exact hnA.2 (by rw [this]; exact w438260)
    · exact Finset.disjoint_left.1 w243059
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, w438260⟩)) (by simp [hnA.1])
  · intro t
    rw [w760627]
    exact v747052.Hom.v333374 _ (fun U hU => v747052.v968609.gen (w119323 (w225091.w931970 w240261 w847787)
      (w225091.w440788 w240261 w847787) hU)) (hw0 t)

end w920300.w528406
