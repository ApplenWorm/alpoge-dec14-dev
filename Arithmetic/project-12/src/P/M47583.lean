module

public import P.M49649

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}
open v747052 v747052.Sub

private theorem w573074 (q : ℕ) (x : Fin (q + 1) → M.W) : v089970 M.W (v724479 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [w830422, v724479]

private theorem w310848 (q : ℕ) : v724479 K (q + 1) 0 = v724479 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, v724479, trunc, eq_comm]

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w902686 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.w545655 g (q + 1) X ≤
    w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X 0) + 𝔟.w545655 g q fun i => X (i + 1) := by
  have lead : (𝔟.w324956 g (q + 1)).map (v724479 K (q + 1) 0) = 𝔟.v892529 (w110438 g) := by
    rw [w310848, ← Sub.v708928, 𝔟.w147143 hg (by omega), 𝔟.w199389 hg]
  have w433116 := 𝔟.w852811 hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at w433116
  rw [← w433116, w545655, w322504.w361357 (v724479 K (q + 1) 0), w545655, inf_assoc]
  refine add_le_add (w322504.w367611.monotone ((v101918 _ _ _).trans (inf_le_inf lead.le ?_)))
    (w322504.w367611.monotone (inf_le_inf_left _ fun x hx => (w380618 _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [w573074]
    exact (w380618 _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (w380618 _ x).1 hx.1 i.succ) i
    exact w573074 q x ▸ hx.2

theorem w892110 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.w545655 g q X ≤ ∑ i : Fin q, w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [w719003]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.w902686 hg q X).trans (add_le_add_right (ih _) _)

theorem w225071 : w322504.w553964 (𝔟.v892529 (w110438 g)) = 𝔟.v857391 := by
  simpa [w545655, w800802, 𝔟.w476950 hg] using (𝔟.w500662 hg fun _ => ⊤).symm

theorem w703503 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.w545655 g q X = ∑ i : Fin q, w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [w719003]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.w852811 hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, w322504.w629957]
    · simp [w545655, h, w800802, 𝔟.w476950 hg, 𝔟.w225071 hg]

theorem w107069 (z : M.F) (q : ℕ) : 𝔟.w446744 g z q ≤ w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z * q := by
  have const : ∀ (y : M.F) a, (w657597.const (𝔟.v892529 (w110438 g))).w582301 g q y a =
      ∑ i : Fin q, w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [w582301, w545655, w494597 _ hg, w139815, w918782]
  rw [← w838609 hg, w628424, w628424]
  refine integral_mono (w974207 _ g q z 0) (w974207 _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.w892110 hg q fun i => z.step (a - i))
    (𝔟.w703503 hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => w560912.w747297 (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (w560912.w185575 h)

theorem w863831 (z : M.F) : 𝔟.v748064 g z ≤ w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z := by
  refine le_of_tendsto (𝔟.w318974 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.w107069 hg z q)

end w657597
end w904492
end w357961
