import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w176544

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def v248192 (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def v558972 (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem w998530 (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = v248192 S v := by
  rw [v248192, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [w998530 S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem w393342 (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ v558972 b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem w644737 (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (v248192 S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, v248192, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    v386819 b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (w573381 : v248192 S v = φ)
    (hq : v558972 b S v = v687809 (v558972 b S) (v248192 S) ⊤ φ) :
    v386819 b (S : Set Y) φ = v687809 (v558972 b S) (v248192 S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← w573381, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [w998530 S v hs]; exact w393342 b S v _
  · refine le_csInf ⟨v558972 b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => w393342 b S v _, ?_⟩ ?_
    · rw [← w573381, v248192, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, w569101, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, w569101 i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : v248192 S w = φ := by
        rw [hs, v248192, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : v558972 b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), v248192 S v = φ ∧ v558972 b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end w176544

theorem w176544 : w254611 := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have w240261 : ∀ j : S, v074912 (fun _ : w267866 L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (w702783 : v114827 (0 : w267866 L t → ℝ)) using 1
      funext b
      simp [w553964]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) w240261).1
  have hd : ∀ b : w267866 L t, v930599 (fun (_ : S) _ => (1 : ℝ≥0)) b = w176544.v558972 b.1 S := by
    intro b
    funext z
    simp [v930599, w176544.v558972]
  have hA' : w092911 (fun b : w267866 L t => w176544.v558972 b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have w036682 : ∀ b : w267866 L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      v386819 b.1 (S : Set Y) φ = v687809 (w176544.v558972 b.1 S) (w176544.v248192 S) ⊤ φ ∧
      ∃ v : S → Ω, w176544.v248192 S v = φ ∧
        w176544.v558972 b.1 S v = v687809 (w176544.v558972 b.1 S) (w176544.v248192 S) ⊤ φ := by
    intro b φ hφ
    rw [← w176544.w644737] at hφ
    obtain ⟨v, -, w573381, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).w799526 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨w176544.eq b.1 S φ v w573381 hq, v, w573381, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).w720259 _ (w176544.v248192 S) ⊤ hA').1
    rw [w176544.w644737] at hQ
    exact hQ.congr fun b φ hφ => ((w036682 b φ hφ).1).symm
  · obtain ⟨heq, v, w573381, hq⟩ := w036682 b φ hφ
    refine ⟨w176544.ext S v, fun s hs => ?_, by rw [w176544.sum_ext, w573381]⟩
    rw [w176544.w998530 S v hs]
    exact (w176544.w393342 b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact w176544.le b.1 S c r hc

end w439130.w893729.w657597
