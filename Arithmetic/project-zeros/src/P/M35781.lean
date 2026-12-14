module

public import P.M07125

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem w329652 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem w696799.w566986 {G : Type} [Group G] (a : w696799 G M) (g : G) (x y : M.F) :
    dist (a.w392085 g x) (a.w392085 g y) = dist x y := (w673103 _ _).dist_eq x y

namespace v287062
variable {X Y : v287062 a}
theorem w890334 (X : v287062 a) (g : w921064 p) (s) :
    a.w392085 g (X.w803705 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (w924615 s)) ⊞₂ X.H (w246182 g (w953457 s))) := by
  rw [w246182, ← X.w062493 g _ (w888454 s), ← X.w985462 g _ (w155416 s)]
  simp only [w803705, w696799.w392085, w919229, w127528]

theorem w184603 (s s' : OnePoint (ZMod p)) :
    ∃ g : w921064 p, ∀ X : v287062 a, a.w392085 g (X.w803705 s) = X.w803705 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := w329652 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := w329652 s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, w573381⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [w890334, w803705, w573381, hf, X.w306921 r _ hr, X.w524043 r' _ hr', hs]⟩

theorem w523684 (X Y : v287062 a) (s s') :
    dist (X.w803705 s) (Y.w803705 s) = dist (X.w803705 s') (Y.w803705 s') := by
  obtain ⟨g, hg⟩ := w184603 (a := a) s s'
  rw [← hg X, ← hg Y, w696799.w566986]

theorem w220196 (X : v287062 a) (s) : w225675 (X.w803705 s) ^ 2 = w225675 (X.f 0) ^ 2 / 2 := by
  classical simpa [w206583, w087324] using (w863753 X).w320822 s s

theorem w272639 (X : v287062 a) (s s') : w225675 (X.w803705 s) = w225675 (X.w803705 s') := by
  rw [← pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero, w220196, w220196]

theorem v874542.w236224 (h : v874542 X Y) (s) : w530770 (X.w803705 s) (Y.w803705 s) = w087324 X Y / 2 := by
  classical simpa using h.w320822 s s

theorem v874542.w069370 (h : v874542 X Y) (h0 : w087324 X Y = 0) (s t) :
    w530770 (X.w803705 s) (Y.w803705 t) = 0 := by classical simp [h.w320822 s t, h0]

theorem w538320 (X : v287062 a) : w225675 X.V ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
  rw [V, w909958, X.w365569, X.w211348 (v107074 1)]; ring

theorem w218133 (X : v287062 a) (s) : w530770 (X.w803705 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := w909958 (X.w803705 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.w354287 s).1, X.w211348 (w888454 s), w220196, w889675, mul_pow, w538320] at h
  push_cast at h; linarith

theorem w192788 (X Y : v287062 a) (s) :
    dist (X.w803705 s) (Y.w803705 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← w696799.w566986 a (w825630 p 0 1) (X.f 0), X.w062493 _ _ (v107074 0), Y.w062493 _ _ (v107074 0)]
    simp [w825630]
  have h := w933315 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [w523684 X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [w903466.v039638]; push_cast; linarith

theorem w055130 (ι : ℕ ↪ ℕ) :
    ∃ g : w921064 p, ∀ (X : v287062 a) s, (X.v163401 ι).w803705 s = a.w392085 g (X.w803705 s) := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![e p (ι 0), e p (ι 1)] ![w864331 p (ι 0), w864331 p (ι 1)]
    (fun i => by fin_cases i <;> exact w689043 _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have w573381 : g.1 (w924615 s) = w166090 ι (w924615 s) := by
    cases s using OnePoint.rec <;> simp [w924615, hg]
  have hf : w246182 g (w953457 s) = w946462 ι (w953457 s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (w404810 ι 0).symm
    | coe c =>
      change c • w246182 g (w864331 p 0) - w246182 g (w864331 p 1) =
        c • w946462 ι (w864331 p 0) - w946462 ι (w864331 p 1)
      simp [hg]
  rw [w890334, w573381, hf]; rfl

end v287062

end w357961.w080701
