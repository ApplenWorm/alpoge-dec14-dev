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
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.w783979.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.v857391]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def w311487 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem w245287 (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [w078104 q e, ← w188303 (e' := e + 1) (by simp), ← v747052.Sub.v708928]
    exact v146988 _ (w487153 𝔟.sat.mul fun j hj => by simp; omega)

theorem w064699 (p : K[X]) (e q : ℕ) : (𝔟.b e).map (w165934 p e q) ≤ w311487 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← w188303 le_rfl q, ← v747052.Sub.v708928]
  exact v146988 _ (w487153 𝔟.sat.mul fun j hj => by omega)

theorem w471086 (q : ℕ) : w553964 (w311487 𝔟 q) = q * 𝔟.v857391 := by
  have h := (w694147.w446637 (L := M.Sub (Fin q)) (w245287 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (w005753 𝔟 q)
  rw [w125694 (w198078 q e) (w441130 q e) (𝔟.b (e + q)),
    (w046221.v235622 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem w962949 {q q' : ℕ} (h : q ≤ q') : (w311487 𝔟 q').map (trunc K q q') = w311487 𝔟 q := by
  simp only [w311487, v818941, v747052.Sub.v708928, w620242 h]

theorem w165131 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (w311487 𝔟 q).map (w165934 (r * X ^ i) q n) ≤ w311487 𝔟 n := by
  simp only [w311487, v818941, v747052.Sub.v708928, w267693 r hn]
  exact iSup_le fun e => w064699 𝔟 _ e n

theorem w573863 (r : K[X]) (q : ℕ) : (w311487 𝔟 q).map (w165934 r q q) ≤ w311487 𝔟 q := by
  simpa using w165131 𝔟 r (i := 0) (le_refl q)

theorem w836709 (q i : ℕ) : (w311487 𝔟 (q + i)).v663963 (w165934 (X ^ i) q (q + i)) = w311487 𝔟 q := by
  refine (w260732 (w122697.1 ?_) ?_).symm
  · simpa using w165131 𝔟 1 (le_refl (q + i))
  · have h := w125694 (w198078 i q) (w441130 i q) (w311487 𝔟 (q + i))
    rw [w962949 𝔟 (Nat.le_add_left i q), w471086, w471086, Nat.cast_add] at h
    rw [w471086]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w588306 (e : ℕ) : (w741098 g e)⁻¹ = w741098 g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← w582074, Matrix.mul_nonsing_inv g hg.isUnit, w593872])

theorem w093721 {e : ℕ} (A : M.Sub (Fin e)) : A.v663963 (w741098 g e) = A.map (w741098 g⁻¹ e) := by
  rw [w081187 (w879700 hg e), w588306 hg]

theorem w595487 : w889322.v795985 fun e => (𝔟.b e).v663963 (w741098 g e) := by
  simp only [w093721 hg]
  simpa using 𝔟.sat.w091073 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def w667821 : w657597 M := ⟨_, w595487 𝔟 hg⟩

theorem w197430 (q : ℕ) : 𝔟.w324956 g q = w311487 (w667821 𝔟 hg) q := rfl

theorem w653077 : (w667821 𝔟 hg).v857391 = 𝔟.v857391 :=
  (w966847 fun e => (w669972 (w489767 (w879700 hg e)) _).symm.trans
    (congrArg w553964 (w428160 (w879700 hg e) _))).1

theorem w476950 (q : ℕ) : w553964 (𝔟.w324956 g q) = q * 𝔟.v857391 := by rw [w197430 𝔟 hg, w471086, w653077]

theorem w210696 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (w194193 g q e) = (A.v663963 (w741098 g e)).map (trunc K q e) := by
  rw [w081187 (w879700 hg e), v747052.Sub.v708928, w194193]

omit hg in
theorem w429431 (e : ℕ) : w781849 (w110438 g) e * w741098 g e = g.det ^ (e - 1) • (v724479 K 1 0 * trunc K 1 e) := by
  rw [w911748]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [w781849, w110438, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, v724479, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem w199389 : (𝔟.w324956 g 1).map (v724479 K 1 0) = 𝔟.v892529 (w110438 g) := by
  rw [w657597.w324956, v818941]
  refine iSup_congr fun e => ?_
  rw [v747052.Sub.v708928, ← w583701 (hg.isUnit.pow (e - 1)), ← w429431, ← v747052.Sub.v708928,
    w428160 (w879700 hg e)]

omit hg in
theorem w866007 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (w264436 fun _ => S).map t ≤ w264436 fun _ => S := by
  have h : ∀ n, (w264436 fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    w998530 fun x => (w380618 _ x).trans v998217.symm
  rw [h, h]
  exact w458927 t S

theorem w494597 (S : M.Sub Unit) (q : ℕ) : (w657597.const S).w324956 g q = w264436 fun _ => S := by
  refine w260732 (iSup_le fun e => ?_) ?_
  · rw [← w210696 hg]
    exact w866007 _ S
  · simp [w918782, w476950 _ hg, w657597.w729159]

end w042289
end w904492
end w357961
