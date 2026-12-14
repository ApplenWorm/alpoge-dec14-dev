module

public import P.M26387
public import P.M28404
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M00706

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w050706

variable {p m : ℕ}

theorem w020045 {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (v663444 a) = v663444 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem w433493 {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    v481252 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [w035008, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (v663444 _) = v663444 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ}

theorem w565287 (X : w248723 m Ω κ) {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.w677758 s (X.w110838 a) = X.w110838 a := by
  refine w816164.ext ?_ ?_
  · change X.act.w392085 s (X.w110838 a).up = (X.w110838 a).up
    rw [X.w778701, X.w163620 s _ (.inl (Submodule.fg_span_singleton _)), v657442, w002690, Set.image_singleton,
      w020045 hs ha0 hai]
  · change X.act.w392085 s (X.w110838 a).w807418 = (X.w110838 a).w807418
    rw [X.w198644, X.w163620 s _ (.inr (w804277.w079863 a)), w433493 hs ha0 hai]

end w050706

open w050706 in
theorem w482920 : w050706 := by
  intro w188591 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • w287216 ((X.w110838 a).tor p D (w717125 D t)) • y =
      w287216 ((X.w110838 a).tor p D (w717125 D t)) • y := fun D => by
    rw [smul_smul, X.w434651, w565287 X hs ha0 hai, mul_smul, hy]
  have hT' : w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((w188591 p Ω _).2.1 _ _ hT hT').symm

end w920300.w296662.w565755.v084879
