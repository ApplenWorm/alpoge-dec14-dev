module

public import P.M20071
import P.M11041
import P.M11882

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.v996350
open w352097

variable {R : w913560} {S : v232698 R} {T : ℕ → w456370 S.A}

private theorem w844922 (p q : v930451 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (w758492.mk p) (w758492.mk q))) :=
  (w758492.w844922 p q).congr fun i => w226807 S i _

private theorem w367667 (x : S.X) : ∃ y : w838045 S, S.v208099 y.val x.1 ∧ x.1 = w758492.mk y := by
  obtain ⟨adm, b, e⟩ := S.w851747 x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem w858613 (g : w675311) (x : S.X) :
    ∃ y y' : w838045 S, x.1 = w758492.mk y ∧ (g • x).1 = w758492.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := w367667 x
  obtain ⟨-, b, e'⟩ := (rep.v481252 g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem w193470 {x z : S.w769829} {y y'} (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => w903466.w530770 (y i).w219048 (y' i).w219048 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (w903466.w530770 x z)) := by
  have lim := (h.w826453 h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [w560912.w401340 (w136977 S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).v602443)
include H

private theorem w851377 (g : w675311) (x : S.X) : w716396 H (g • x).1 = g • w716396 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := w858613 g x
  rw [e, e', w196292, w196292, v691370]
  exact w758492.v767143 (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.w628312 _ _))

private theorem w789743 (x : S.X) : dist (w716396 H x.1) (w716396 H 0) = w903466.w225675 x.1 := by
  obtain ⟨y, rep, e⟩ := w367667 x
  refine tendsto_nhds_unique ?_ rep.w795797.2.1
  rw [e, w196292, w041352]
  exact (w844922 _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.w791263 _))

private theorem w561878 (x : S.w769829) : v767560.w496661 (w705387 x : w977758 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  obtain ⟨m, hm⟩ := w758492.w838677 p q ht
  rw [w758492.w428362 p q m ht hm]
  refine le_of_tendsto_of_tendsto (((w558523 H y p).const_mul _).add ((w558523 H y q).const_mul _))
    (w558523 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.w144505 _ _ _ t ht) (sq_nonneg _)

private theorem w760464 (x : S.w769829) : w705387 x (w716396 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  rw [w041352]
  refine tendsto_nhds_unique (w558523 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [v930451.v929462, hi.w462505, zero_div]

private theorem w853980 (t : ℝ≥0) (x : S.w769829) (p : w977758 S T) : w705387 (t • x) p = t * w705387 x p := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [w758492.v691370]
  refine tendsto_nhds_unique (w558523 H _ p) (((w558523 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [w758492.w132716, hi.w110835, mul_div_assoc]

private theorem w931491 (g : w675311) (x : S.X) (p : w977758 S T) : w705387 (g • x).1 (g • p) = w705387 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := w858613 g x
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [e, e', v691370]
  refine tendsto_nhds_unique (w558523 H _ _) ((w558523 H y p).congr' (H.mono fun i hi => ?_))
  simp only [v930451.v481252, hy, hi.w588041]

private theorem w091637 (x z : S.w769829) (p q : w977758 S T) :
    (w705387 x p - w705387 z p) - (w705387 x q - w705387 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨y', rfl⟩ := w758492.v011895 z
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  refine le_of_tendsto_of_tendsto (((w558523 H y p).sub (w558523 H y' p)).sub
    ((w558523 H y q).sub (w558523 H y' q))) ((w758492.w844922 y y').mul (w844922 p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, w226807, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.w200129 _ _ _ _) (sq_nonneg _)

private theorem w347162 (x z : S.X) : w903466.w530770 x.1 z.1 ≤ w705387 x.1 (w716396 H z.1) := by
  obtain ⟨y, rep, e⟩ := w367667 x
  obtain ⟨y', w177215, e'⟩ := w367667 z
  refine le_of_tendsto_of_tendsto (w193470 rep w177215) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', w196292]
    exact w558523 H y (w894376 H y')
  · exact div_le_div_of_nonneg_right (hi.w908617 _ _) (sq_nonneg _)

private theorem w340980 (x : S.w769829) (p : w977758 S T) :
    dist p (w716396 H x) ^ 2 ≤ dist p (w716396 H 0) ^ 2 + w903466.w225675 x ^ 2 - 2 * w705387 x p := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [w196292, w041352]
  refine le_of_tendsto_of_tendsto ((w844922 p _).pow 2) ((((w844922 p v930451.v929462).pow 2).add
    ((w758492.w795797 y).pow 2)).sub ((w558523 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [w226807, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.w534185 _ _) (sq_nonneg _)

theorem w177604 : (w960630 H).v602443 where
  w628312 := w851377 H
  w623901 x y := ((w080438 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  w791263 := w789743 H
  w144505 x := w561878 H x.1
  w462505 x := w760464 H x.1
  w110835 t x := w853980 H t x.1
  w588041 := w931491 H
  w200129 x y := w091637 H x.1 y.1
  w908617 := w347162 H
  w534185 x := w340980 H x.1

end w357961.w075803.v996350
