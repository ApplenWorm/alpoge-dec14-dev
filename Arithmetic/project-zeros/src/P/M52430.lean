module

public import P.M85788
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M60767
public import P.M96269
public import P.M00706
public import P.M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w740812

variable {p : ℕ} {m : ℕ} {s : w234091 p m} {i : ℕ}

theorem w851722 (hs : w151472 s i) (l : ℕ) : w080701.v099498 s l = w080701.v099498 1 (Equiv.swap 0 i l) := by
  simp only [w080701.v099498, hs l]
  rfl

theorem w123880 (hs : w151472 s i) : s.1 (v663444 0) = v663444 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem w984002 (hs : w151472 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (w851722 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [w851722 hs, Equiv.swap_apply_self]

theorem w711154 [Fact p.Prime] (hs : w151472 s i) {N : w943200 p m} (h : w858603 1 0 N) : w858603 1 i (v481252 s N) := by
  have w043798 := h.v481252 s
  rw [mul_one] at w043798
  unfold w858603 at w043798 ⊢
  rw [w984002 hs, w851722 hs, Equiv.swap_apply_left] at w043798
  exact w043798

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w195504 (g : w234091 p m) {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ) (x : Ω.F) :
    w169362 h (X.a g • x) = w169362 ((X.act.w880008 g).comp h) x :=
  w560912.ext (funext fun _ => rfl)

theorem w179833 (hs : w151472 s i) {y : Ω.F} (hy : X.Over {N | w858603 1 0 N} y) :
    X.Over {N | w858603 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [w195504]
  refine hy M _ _ n fun N hN => ?_
  rw [← w195504, X.w217645 s (w858603.w207211 hN)]
  exact hn _ (w711154 hs hN)

end w740812

open w740812 in
theorem w349368 : w740812 := by
  intro p _ m Ω κ X Λ s i v j hs w961853 w731994 w573381 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j w961853 w731994 w573381 hj hs
  refine ⟨fix ▸ w179833 hs (Λ.w119464 v j w961853 w573381 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.w391512 v j w961853 w573381 hj)
  simp only [w033884.w658576] at law
  rwa [fix, X.w217645 s (.inl (w616680 (v663444 0) (m + 1 - j))),
    X.w217645 s (.inl (Submodule.fg_span_singleton (v663444 0 : w617383 p m))), w295315, w002690, Set.image_singleton,
    w123880 hs] at law

end w920300.w296662.w565755.v084879
