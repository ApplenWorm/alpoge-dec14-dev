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

private theorem w573074 (q : ℕ) (x : Fin (q + 1) → M.W) :
    v089970 M.W (v724479 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [w830422, v724479]
private theorem w310848 (q : ℕ) : v724479 K (q + 1) 0 = v724479 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [v724479, trunc, Matrix.mul_apply, eq_comm]

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w902686 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.w545655 g (q + 1) X ≤
    w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X 0) + 𝔟.w545655 g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have w441061 : 𝔟.w324956 g (q + 1) ⊓ w264436 (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).v663963 (v724479 K (q + 1) 0) =
      𝔟.w324956 g (q + 1) ⊓ w264436 fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [v105341, Submodule.mem_inf, v747052.Sub.v205885, w573074, v747052.Sub.v860310, w380618,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : w322504.w553964 (M := M) (𝔟.w324956 g (q + 1) ⊓ w264436 fun i : Fin (q + 1) => Y i) = 𝔟.w545655 g q fun i => X (i + 1) :=
    (𝔟.w852811 hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have w428092 : (𝔟.w324956 g (q + 1) ⊓ w264436 fun i : Fin (q + 1) => X i).map (v724479 K (q + 1) 0) ≤
      𝔟.v892529 (w110438 g) ⊓ X 0 := by
    refine le_inf ((Sub.v146988 _ inf_le_left).trans_eq ?_) ?_
    · rw [w310848, ← Sub.v708928, 𝔟.w147143 hg (by omega), 𝔟.w199389 hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [w573074]
      exact (w380618 _ x).1 hx.2 0
  rw [w545655, w322504.w361357 (v724479 K (q + 1) 0), w441061, hY]
  gcongr
  exact w322504.w367611.monotone w428092

theorem w892110 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.w545655 g q X ≤ ∑ i : Fin q, w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [w719003]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.w902686 hg q X).trans (by simpa using ih _)

theorem w225071 : w322504.w553964 (𝔟.v892529 (w110438 g)) = 𝔟.v857391 := by
  refine 𝔟.w453610 fun h => hg ?_
  simp_all [w110438, Matrix.det_fin_two]

theorem w703503 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.w545655 g q X = ∑ i : Fin q, w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.w719003]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.w852811 hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, w322504.w629957]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.w719003, 𝔟.w225071 hg] using
        𝔟.w790136 hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem w107069 (z : M.F) (q : ℕ) : 𝔟.w446744 g z q ≤ w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z * q := by
  set S := 𝔟.v892529 (w110438 g)
  have hc (y : M.F) (a : ℝ) : (const S).w582301 g q y a = ∑ i : Fin q, w322504.w553964 (M := M) (S ⊓ y.step (a - i)) := by
    rw [w582301, w545655, w494597 S hg, w139815, w918782]
  have h0 (a : ℝ) : 𝔟.w582301 g q 0 a = (const S).w582301 g q 0 a := by
    rw [hc, w582301, 𝔟.w703503 hg]
    intro i
    simp only [w560912.w767154]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← w838609 hg S, w628424, w628424]
  refine integral_mono (𝔟.w974207 g q z 0) ((const S).w974207 g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.w892110 hg q _

theorem w863831 (z : M.F) : 𝔟.v748064 g z ≤ w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z :=
  le_of_tendsto (𝔟.w318974 hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.w107069 hg z q)⟩)

end w657597
end w904492
end w357961
