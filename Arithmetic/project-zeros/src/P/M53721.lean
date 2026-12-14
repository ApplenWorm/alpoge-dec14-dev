module
public import P.M58573
public import P.M12870
public import P.M12628

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v359527
variable (Z : v359527)

structure v349236 (ℓ : ℕ) where
  R : w733841 w142571.v818032 (Z.Δ ℓ)
  act : R.T.w696799 (w354531 v642603)
  w219582 : ∀ (g : w354531 v642603) x, x.v818032 → act.app g (R.U x) = R.U (x.move g.1)
  w546284 : w530795 Z.M R.T
  w820058 : ∀ x b, x.v818032 → w546284.w199037 ((Z.F x).step b) = R.w617739 x b

theorem w195933 : Set.range (w647159 w142571.v818032 Z.F) = w437487 w142571.v818032 Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem w391324 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.v349236 ℓ) := by
  have hu : v354363 w142571.v818032 Z.J (Z.Δ ℓ) := ⟨Z.model.w071617.w727006 ℓ hℓ, Z.model.w071617.le ℓ hℓ⟩
  obtain ⟨R⟩ := w714102 w982588 Z.model hu
  obtain ⟨act, hact⟩ := R.w677320 w982588 hu.w727006
  have hp := Z.w344248 hℓ R
  obtain ⟨b, hb⟩ := w195259 Z.M Z.rep.mass R.T (w647159 w142571.v818032 Z.F)
    (fun p => R.w617739 p.1.1 p.2) (by rw [w195933]; exact Z.gen)
    (fun p => (R.w696797 w982588 hu.w727006 hp p.1.2 p.2).1)
    ⟨(⟨w142571.v665726, w982588.zero⟩, 0), by simp [w647159, Z.rep.zero, w560912.w767154],
      by simp [R.w732028 w982588 hu.w727006 hp]⟩
    (fun v a => Z.w111144 hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, w219582 := hact, w546284 := b, w820058 := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace v349236
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ)
include hℓ
theorem w391798 : D.R.T.v001542 ℓ := D.R.w391798 hℓ w982588 Z.model
theorem w774904 (g : w354531 v642603) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.w546284.w199037 S) = D.w546284.w199037 ((Z.w554418.act.hom g).app ι S) := by
  refine D.w546284.w774904 Z.rep.mass Z.w554418.act Z.w554418.w610832 D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : v354363 w142571.v818032 Z.J (Z.Δ ℓ) := ⟨Z.model.w071617.w727006 ℓ hℓ, Z.model.w071617.le ℓ hℓ⟩
  rw [D.w820058 x c hx]
  erw [Z.w554418.w844495 g x c hx]
  exact (D.R.w520897 w982588 hu.w727006 (Z.w344248 hℓ D.R) D.act D.w219582 g hx c).trans
    (D.w820058 _ c (w982588.move hx g.2)).symm
end v349236
end v359527

end w357961
