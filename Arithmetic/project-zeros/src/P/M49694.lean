module
public import P.M64423
public import P.M22454

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M)

theorem w966847 {N : w322504.{0} K} {𝔞 : w657597 N} {𝔟 : w657597 M} (h : ∀ e, w553964 (𝔞.b e) = w553964 (𝔟.b e)) :
    𝔞.v857391 = 𝔟.v857391 ∧ (𝔞.w015542 ↔ 𝔟.w015542) ∧ 𝔞.v201174 = 𝔟.v201174 := by
  simp only [w657597.w015542, w657597.v201174, w657597.v857391, h, and_self]

theorem w005753 (q : ℕ) : Tendsto (fun e => w553964 (𝔟.b (e + q)) - w553964 (𝔟.b e)) atTop (𝓝 (q * 𝔟.v857391)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.w783979.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => w553964 (𝔟.b (e + i))) q

def w311487 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem w245287 (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (w165934 1 e e')).map (trunc K q e') := by
        rw [v747052.Sub.v708928, w188303 hp, w078104]
    _ ≤ _ := v747052.Sub.v146988 _ (w487153 (w618261 𝔟.sat) fun j hj => by simp; omega)
theorem w064699 (p : K[X]) (e q : ℕ) : (𝔟.b e).map (w165934 p e q) ≤ w311487 𝔟 q := by
  rw [← w188303 (le_refl (p.natDegree + e)) q, ← v747052.Sub.v708928]
  exact (v747052.Sub.v146988 _ (w487153 (w618261 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem w471086 (q : ℕ) : w553964 (w311487 𝔟 q) = q * 𝔟.v857391 := by
  have h := (w694147.w446637 (w245287 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((w005753 𝔟 q).congr fun e => ?_)
  rw [w125694 (w198078 q e) (w441130 q e) (𝔟.b (e + q)),
    (w046221.v235622 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem w962949 {q q' : ℕ} (h : q ≤ q') : (w311487 𝔟 q').map (trunc K q q') = w311487 𝔟 q := by
  simp only [w311487, w322504.v818941, v747052.Sub.v708928, w620242 h]
theorem w165131 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (w311487 𝔟 q).map (w165934 (r * X ^ i) q n) ≤ w311487 𝔟 n := by
  simp only [w311487, w322504.v818941, v747052.Sub.v708928, w267693 r hn]
  exact iSup_le fun e => w064699 𝔟 _ e n
theorem w573863 (r : K[X]) (q : ℕ) : (w311487 𝔟 q).map (w165934 r q q) ≤ w311487 𝔟 q := by
  simpa using w165131 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem w836709 (q i : ℕ) : (w311487 𝔟 (q + i)).v663963 (w165934 (X ^ i) q (q + i)) = w311487 𝔟 q := by
  have hle : w311487 𝔟 q ≤ (w311487 𝔟 (q + i)).v663963 (w165934 (X ^ i) q (q + i)) :=
    v747052.Sub.w122697.1 (by simpa using w165131 𝔟 1 (i := i) (q := q) le_rfl)
  refine (w260732 hle ?_).symm
  have h := w125694 (w198078 i q) (w441130 i q) (w311487 𝔟 (q + i))
  rw [w962949 𝔟 (Nat.le_add_left i q)] at h
  push_cast [w471086] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem w588306 (e : ℕ) : (w741098 g e)⁻¹ = w741098 g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← w582074, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), w593872]
theorem w093721 {e : ℕ} (A : M.Sub (Fin e)) : A.v663963 (w741098 g e) = A.map (w741098 g⁻¹ e) := by
  rw [w081187 (w879700 hg e), w588306 hg]
theorem w595487 : w889322.v795985 fun e => (𝔟.b e).v663963 (w741098 g e) := by
  simp only [w093721 hg]
  exact 𝔟.sat.w091073 (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def w667821 : w657597 M := ⟨_, w595487 𝔟 hg⟩
theorem w197430 (q : ℕ) : 𝔟.w324956 g q = w311487 (w667821 𝔟 hg) q := rfl
private theorem w666973 (e : ℕ) : w553964 ((w667821 𝔟 hg).b e) = w553964 (𝔟.b e) := by
  rw [show (w667821 𝔟 hg).b e = _ from w093721 hg (𝔟.b e)]
  exact w669972 (w489767 (w879700 (by simpa using hg) e)) _
theorem w653077 : (w667821 𝔟 hg).v857391 = 𝔟.v857391 := (w966847 (w666973 𝔟 hg)).1
theorem w476950 (q : ℕ) : w553964 (𝔟.w324956 g q) = q * 𝔟.v857391 := by
  rw [w197430 𝔟 hg, w471086, w653077]
theorem w210696 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (w194193 g q e) = (A.v663963 (w741098 g e)).map (trunc K q e) := by
  rw [w093721 hg, v747052.Sub.v708928, ← w588306 hg]
  rfl
omit hg in
private theorem w550109 (c : K) (e : ℕ) :
    w781849 (c • w110438 g) e * w741098 g e = (c * g.det) ^ (e - 1) • (v724479 K 1 0 * trunc K 1 e) := by
  rw [w911748]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [w781849, v724479, trunc, Matrix.mul_apply, w110438, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem w429431 (e : ℕ) : w781849 (w110438 g) e * w741098 g e = g.det ^ (e - 1) • (v724479 K 1 0 * trunc K 1 e) := by
  simpa using w550109 (g := g) 1 e
theorem w199389 : (𝔟.w324956 g 1).map (v724479 K 1 0) = 𝔟.v892529 (w110438 g) := by
  rw [← 𝔟.w407761 _ (inv_ne_zero hg)]
  simp only [w657597.w324956, w657597.v892529, w322504.v818941, v747052.Sub.v708928, w093721 hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := w550109 (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← w588306 hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (w879700 hg e))]
omit hg in
theorem w866007 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (w264436 fun _ => S).map t ≤ w264436 fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  refine (w380618 _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((w380618 _ _).1 hx i) using 1
  ext
  simp [w830422]
theorem w494597 (S : M.Sub Unit) (q : ℕ) : (w657597.const S).w324956 g q = w264436 fun _ => S := by
  have hle : (w657597.const S).w324956 g q ≤ w264436 fun _ => S := iSup_le fun e =>
    (v747052.Sub.v146988 _ (by rw [w093721 hg]; exact w866007 _ _)).trans (w866007 _ _)
  refine w260732 hle ?_
  simp [w476950 _ hg, w918782, w657597.w729159]

end w042289
end w904492
end w357961
