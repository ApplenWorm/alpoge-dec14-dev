module

public import P.M26387
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M10674
public import P.M00706
public import P.M60767
public import P.M96269
public import P.M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w139229

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w930126 (g : w234091 p m) (c : v608917 p) (v : w844553 p) : w988010 g (c • v) = c • w988010 g v := by
  unfold w988010
  rw [Finsupp.sum_smul_index (h := fun l x => x • w018176 (g.1 (v663444 l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem w115926 (g : w234091 p m) (hg : g.1 (v663444 0) = v663444 0) (k : ℕ) : v481252 g (v642264 (v663444 0) k) = v642264 (v663444 0) k := by
  rw [w295315, hg]

theorem w390649 (g : w234091 p m) (hg : g.1 (v663444 0) = v663444 0) : v481252 g (v657442 (v663444 0 : w617383 p m)) = v657442 (v663444 0) := by
  rw [v657442, w002690, Set.image_singleton, hg]

theorem w523553 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (hh : v481252 g (hyp 1 0) = hyp 1 0) {N : w943200 p m}
    (h : w858603 1 0 N) : w858603 1 0 (v481252 g N) := by
  have w043798 := h.v481252 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← w035008, hh]
  unfold w858603 at w043798 ⊢
  rw [hyp_eq] at w043798
  simp only [w080701.v099498, mul_one, hg] at w043798
  exact w043798

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w195504 (g : w234091 p m) {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ) (x : Ω.F) :
    w169362 h (X.a g • x) = w169362 ((X.act.w880008 g).comp h) x :=
  w560912.ext (funext fun _ => rfl)

theorem w182647 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (hh : v481252 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | w858603 1 0 N} y) : X.Over {N | w858603 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [w195504]
  refine hy M _ _ n fun N hN => ?_
  rw [← w195504, X.w217645 g (w858603.w207211 hN)]
  exact hn _ (w523553 hg hh hN)

end w139229

open w139229 in
theorem w684214 : w139229 := by
  intro p _ m Ω κ X O g v j y w573381 hg hh hy
  obtain ⟨w119464, law⟩ := hy
  refine ⟨w182647 hg hh w119464, ?_⟩
  have off : ((p : v608917 p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, w573381, _root_.smul_zero]
  have w954871 := X.w217645 g (.inl (w616680 (v663444 0) (m + 1 - j)))
  have w846178 := X.w217645 g (.inl (Submodule.fg_span_singleton (v663444 0 : w617383 p m)))
  rw [w115926 g hg] at w954871
  rw [w390649 g hg] at w846178
  rw [← w930126, ← O.move g _ off hg hh, ← w954871, ← w846178, ← w033884.w658576, ← w033884.w658576, ← w033884.w658576, law]

end w920300.w296662.w565755.v084879
