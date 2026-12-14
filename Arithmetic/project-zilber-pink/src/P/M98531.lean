module
public import P.M96835
public import P.M18360

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}
open v747052 v747052.Sub

theorem w581434 (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    v089970 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [w830422]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem w124109 (q : ℕ) (x : Fin q → M.W) :
    v089970 M.W (w165934 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [w830422, w165934, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

def w545655 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  w322504.w553964 (M := M) (𝔟.w324956 g q ⊓ w264436 fun i : Fin q => X i)

theorem w719003 (X : ℕ → M.Sub Unit) : 𝔟.w545655 g 0 X = 0 := by
  rw [w545655, v747052.Sub.w791961 (_ ⊓ _) ⊤, w322504.w038050]
  simp

theorem w324075 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.w545655 g (q + 1) X = 𝔟.w545655 g q X + 𝔟.v857391 := by
  have hD : (w264436 fun i : Fin (q + 1) => X i) =
      (w264436 fun i : Fin q => X i).v663963 (trunc K q (q + 1)) := by
    refine v747052.Sub.w998530 fun x => ?_
    rw [v747052.Sub.v205885, w380618, w380618, Fin.forall_fin_succ']
    simp [w581434, h]
    rfl
  have w513829 := w322504.w361357 (trunc K q (q + 1)) (𝔟.w324956 g (q + 1))
  rw [𝔟.w147143 hg q.le_succ, 𝔟.w476950 hg, 𝔟.w476950 hg] at w513829
  unfold w545655
  rw [hD, w322504.w361357 (trunc K q (q + 1)) (𝔟.w324956 g (q + 1) ⊓ _), v747052.Sub.w394889,
    𝔟.w147143 hg q.le_succ, inf_assoc, ← v747052.Sub.v584414, inf_bot_eq]
  push_cast at w513829
  linarith

theorem w852811 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.w545655 g (q + 1) X = 𝔟.w545655 g q fun i => X (i + 1) := by
  have hinj : v747052.Sub.v663963 (w165934 (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => v747052.Sub.v860310.2 <| funext fun i => by
      simpa only [w124109, Fin.cons_succ, Pi.zero_apply] using congrFun (v747052.Sub.v860310.1 hx) i.succ
  have hD : (w264436 fun i : Fin q => X (i + 1)) =
      (w264436 fun i : Fin (q + 1) => X i).v663963 (w165934 (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine v747052.Sub.w998530 fun x => ?_
    rw [v747052.Sub.v205885, w380618, w380618, w124109, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (w264436 fun i : Fin (q + 1) => X i) ≤
      v747052.Sub.map (w165934 (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, v747052.Sub.v860310] using (w380618 _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, v747052.Sub.v900321 _, by rw [w124109, ← h0, Fin.cons_self_tail]⟩
  unfold w545655
  rw [hD, ← 𝔟.w646632 hg q 1, ← v747052.Sub.v584414, ← w322504.w669972 hinj,
    v747052.Sub.v116500, inf_eq_right.2 (inf_le_right.trans hle)]

theorem w790136 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.w545655 g (q + n) X = 𝔟.w545655 g q X + n * 𝔟.v857391 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.w324075 hg (h _ (by omega)), ih]
    push_cast
    ring

theorem w731695 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.w545655 g (q + n) X = 𝔟.w545655 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.w852811 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem w500662 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.w545655 g 1 X = w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : v089970 M.W (v724479 K 1 0) x = fun _ => x 0 := by
    funext u
    simp [w830422, v724479]
  have hinj : v747052.Sub.v663963 (v724479 K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    v747052.Sub.v860310.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (v747052.Sub.v860310.1 hx) ())
  have hD : (w264436 fun i : Fin 1 => X i) = (X 0).v663963 (v724479 K 1 0) :=
    v747052.Sub.w998530 fun x => by simp [w380618, hact, Fin.forall_fin_one]
  unfold w545655
  rw [← w322504.w669972 hinj, hD, v747052.Sub.w394889, 𝔟.w199389 hg]

end w657597
end w904492
end w357961
