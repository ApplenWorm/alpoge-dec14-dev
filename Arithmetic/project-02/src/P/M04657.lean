import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w289224 : w145673 := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, w249795⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : w267866 L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ v386819 b.1 (S : Set Y) p.2
  have hμA : w092911 μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => v386819 b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have w004919 := ((hB.2.degree L Ω t ht (Y × Y) Y Y).w720259 μ g (U.prod W) hμA).1
  have w221587 : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : w267866 L t, v386819 b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (w249795 b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → v687809 (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => v687809 (μ b) g (U.prod W), (U.prod W).map g, w004919, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [w221587]; positivity) ?_)
    refine (w249795 b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have w119982 : v885827 b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, w573381, w247319, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).w799526 (μ b) g (U.prod W) w119982).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨w563615, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, w002246⟩ := Submodule.mem_prod.1 w573381
    obtain ⟨c, hc, hcs⟩ := (w249795 b v.2 w002246 1).1 hga
    exact ⟨v.1, hvU, w563615, c, hc, by rw [← w247319, hg, hcs]⟩

end w439130.w893729.w657597
