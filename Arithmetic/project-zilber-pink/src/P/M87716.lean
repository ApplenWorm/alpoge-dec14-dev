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

private theorem w551136 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [w226807, w226807]; ring

private theorem w426968 {x : S.w769829} {y : ℕ → S.A.M.F} (h : S.v208099 y x) :
    ∃ c : w838045 S, (∀ i, c.val i = (y i).w219048) ∧ w758492.mk c = x := by
  have e := h.w795797.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).w219048, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, w758492.v116813.2 (e.congr fun i => ?_)⟩
  · have d := w560912.w473092 (w136977 S.A) (y i) 0
    rwa [w560912.w598705] at d
  · rw [w226807, dist_comm]

private theorem w193470 {x z : S.w769829} {y y'} (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => w903466.w530770 (y i).w219048 (y' i).w219048 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (w903466.w530770 x z)) := by
  obtain ⟨c, hc, rfl⟩ := w426968 h
  obtain ⟨c', hc', rfl⟩ := w426968 h'
  refine (w758492.w826453 c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).v602443)
include H

private theorem w851377 (g : w675311) (x : S.X) : w716396 H (g • x).1 = g • w716396 H x.1 := by
  obtain ⟨-, b, e⟩ := S.w851747 x
  obtain ⟨-, b', e'⟩ := ((S.w851747 x).v481252 g).1
  change w716396 H (S.w415434 g x.1) = _
  rw [e', e, w196292, w196292, v691370]
  exact w758492.v767143 (H.mono fun i hi => hi.w628312 (g i) _)

private theorem w789743 (x : S.X) : dist (w716396 H x.1) (w716396 H 0) = w903466.w225675 x.1 := by
  have h := S.w851747 x
  have lim := h.w795797.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [w196292, w041352]
  refine tendsto_nhds_unique (w758492.w844922 _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [w894376, v930451.v929462]
  rw [w226807, hi.w791263]

private theorem w561878 (x : S.w769829) : v767560.w496661 (w705387 x : w977758 S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  obtain ⟨z, hz⟩ := w758492.w838677 p q ht
  rw [w758492.w428362 p q z ht hz]
  refine le_of_tendsto_of_tendsto (((w558523 H y p).const_mul _).add ((w558523 H y q).const_mul _))
    (w558523 H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.w144505 _ _ _ t ht) (sq_nonneg _)

private theorem w760464 (x : S.w769829) : w705387 x (w716396 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  rw [w041352]
  exact tendsto_nhds_unique (w558523 H y v930451.v929462)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [v930451.v929462, hi.w462505]))

private theorem w853980 (t : ℝ≥0) (x : S.w769829) (p : w977758 S T) : w705387 (t • x) p = t * w705387 x p := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 p
  rw [w758492.v691370]
  refine tendsto_nhds_unique (w558523 H _ q)
    (((w558523 H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [w758492.w132716, hi.w110835, mul_div_assoc]

private theorem w931491 (g : w675311) (x : S.X) (p : w977758 S T) : w705387 (g • x).1 (g • p) = w705387 x.1 p := by
  obtain ⟨-, b, e⟩ := S.w851747 x
  obtain ⟨-, b', e'⟩ := ((S.w851747 x).v481252 g).1
  obtain ⟨q, rfl⟩ := w758492.v011895 p
  change w705387 (S.w415434 g x.1) _ = _
  rw [e', e, v691370]
  exact tendsto_nhds_unique (w558523 H _ _)
    ((w558523 H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.w588041 (g i) _ _).symm))

private theorem w091637 (x z : S.w769829) (p q : w977758 S T) :
    (w705387 x p - w705387 z p) - (w705387 x q - w705387 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨y', rfl⟩ := w758492.v011895 z
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  refine le_of_tendsto_of_tendsto
    (((w558523 H y p).sub (w558523 H y' p)).sub ((w558523 H y q).sub (w558523 H y' q)))
    ((w758492.w844922 y y').mul (w758492.w844922 p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact w551136 i (hi.w200129 _ _ _ _)

private theorem w347162 (x z : S.X) : w903466.w530770 x.1 z.1 ≤ w705387 x.1 (w716396 H z.1) := by
  have hx := S.w851747 x
  have hz := S.w851747 z
  have lim := w193470 hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [w196292]
  exact le_of_tendsto_of_tendsto lim (w558523 H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.w908617 _ _) (sq_nonneg _))

private theorem w340980 (x : S.w769829) (p : w977758 S T) :
    dist p (w716396 H x) ^ 2 ≤ dist p (w716396 H 0) ^ 2 + w903466.w225675 x ^ 2 - 2 * w705387 x p := by
  obtain ⟨y, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 p
  rw [w196292, w041352]
  refine le_of_tendsto_of_tendsto ((w758492.w844922 q (w894376 H y)).pow 2)
    ((((w758492.w844922 q v930451.v929462).pow 2).add ((w758492.w795797 y).pow 2)).sub
      ((w558523 H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.w534185 (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [w226807]; ring
  simp only [w894376, v930451.v929462, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem w177604 : (w960630 H).v602443 where
  w628312 g x := w851377 H g x
  w623901 x z := by
    have h := (w080438 H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  w791263 x := w789743 H x
  w144505 x := w561878 H x.1
  w462505 x := w760464 H x.1
  w110835 t x p := w853980 H t x.1 p
  w588041 g x p := w931491 H g x p
  w200129 x z p q := w091637 H x.1 z.1 p q
  w908617 x z := w347162 H x z
  w534185 x p := w340980 H x.1 p

end w357961.w075803.v996350
