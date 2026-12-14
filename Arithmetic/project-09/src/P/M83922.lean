module

public import P.M33961
public import P.M66984
import P.M40034
import P.M38698
import P.M01694
import P.M59765

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

omit [Infinite K] in
theorem w968921.w178421 (S : w968921 M) : ∃ S' : w366606 M, S'.tow968921 = S := by
  obtain ⟨ρ, hu, w573381, ht⟩ := S.v153612
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (w573381 β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem w968921.w199600 (S : w968921 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.v240138 O ∧
    w322504.w553964 O ≤ ε ∧ S.tow067741.v494659 n ≤ O ∧ S.tow067741.v269580 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.w124604 hε
  exact ⟨S.v440542 N, N, S.w745442 N, hN, S.w110941 N, S.w356843 N⟩
namespace w366606
variable (S : w366606 M)
omit [Infinite K]
theorem w789875 {T : M.Sub Unit} (h : S.v240138 T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (w059592 (A := K)) ∪ Set.range w427728) :=
    w271858 (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.w800359 α ▸ h.w508958 α
    · exact S.w565457 β ▸ h.w189732 β
  | one => simpa using Stab.v122109 T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.v308409
theorem w209998 : S.w132972 (0 : K) = S.tow067741.v204373 :=
  w551076 fun _ => ((S.w800359 0).trans S.w326896.w886436).symm ▸ Stab.v122109 _
theorem w610117 : S.w132972 OnePoint.infty = S.tow067741.w' := by
  have hu : ∀ α, S.ρ (w059592 α) = S.w916375 α := fun α => Units.ext (S.w800359 α)
  have w573381 : ∀ β, S.ρ (w427728 β) = S.w340883 β := fun β => Units.ext (S.w565457 β)
  have e : S.ρ (w543479 OnePoint.infty) = w345583 S.w916375 S.w340883 1 := by simp only [w004024, w345583, map_mul, hu, w573381]
  refine w560912.ext (funext fun a => ?_)
  rw [w132972, w440119, e]
  exact congrFun (S.w779050 one_ne_zero) _
theorem w903118 (a : ℝ) : (S.w132972 (1 : K)).step a = (S.tow067741.v494659 ⌈a - 1 / 2⌉).v945542 (S.u 1) := by
  rw [w132972, w440119, ← S.w800359]
  rfl
theorem w302361 (g : SpecialLinearGroup (Fin 2) K) : w610807 (S.ρ g) S.tow067741.v204373 = S.w132972 (v455516 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := w680326 _ (w186847 g)
  have fix : w610807 (S.ρ (w812066 t * w427728 β)) S.tow067741.v204373 = S.tow067741.v204373 := w551076 fun a => by
    rw [map_mul, Units.val_mul, S.w177433, S.w565457]
    exact (S.tow067741.w808570 _ _).mul ((S.w926324 β).w006465 _)
  rw [w132972, ← congrArg (w610807 (S.ρ (w543479 _))) fix, ← w543881, ← map_mul, ← e, mul_inv_cancel_left]
private theorem w149267 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.w132972 s = w610807 (S.ρ g) S.tow067741.v204373 ∧ S.w132972 s' = w610807 (S.ρ g) S.tow067741.w' := by
  obtain ⟨g, rfl, rfl⟩ := w463395 h
  refine ⟨g, (S.w302361 g).symm, ?_⟩
  have e := S.w302361 (g * w543479 OnePoint.infty)
  rw [map_mul, w543881, ← w132972, S.w610117] at e
  simpa [w359919, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem w851543 {s s' : OnePoint K} (h : s ≠ s') : w560912.w880964 (S.w132972 s) (S.w132972 s') := by
  obtain ⟨g, e, e'⟩ := S.w149267 h
  rw [e, e']
  exact w647146 _ S.tow067741.w431398
theorem w392548 {T : M.Sub Unit} (hT : S.v240138 T) {s s' : OnePoint K} (h : s ≠ s') :
    w560912.w911999 (S.w132972 s) (S.w132972 s') T := by
  obtain ⟨g, e, e'⟩ := S.w149267 h
  rw [e, e']
  exact w690641 (S.w789875 hT g) ((S.tow067741.w023243 T).2 hT.1)
theorem w306334 {O : M.Sub Unit} (hO : S.v240138 O) {n : ℕ} (h₁ : S.tow067741.v494659 n ≤ O) (h₂ : S.tow067741.v269580 (-n) ≤ O) :
    ∃ S' : w366606 (v728589 ⊤ O le_top), S'.tow067741.w083006 n ∧ (∀ s, S'.w132972 s = w346158 ⊤ O le_top (S.w132972 s)) ∧
      ∀ T, S.v240138 T → S'.v240138 (v163401 ⊤ O le_top Unit T) :=
  ⟨S.v687809 hO (S.w789875 hO), S.tow067741.w245596 hO.1 h₁ h₂, S.w274278 hO _, fun _ => hO.v687809⟩
end w366606
end w357961.w080701
