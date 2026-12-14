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
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem w124109 (q : ℕ) (x : Fin q → M.W) :
    v089970 M.W (w165934 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [w830422]
  simp only [w165934, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

def w545655 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  w322504.w553964 (M := M) (𝔟.w324956 g q ⊓ w264436 fun i : Fin q => X i)

theorem w719003 (X : ℕ → M.Sub Unit) : 𝔟.w545655 g 0 X = 0 := by
  rw [w545655, w791961 (_ ⊓ _) ⊥, w322504.w629957]

theorem w324075 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.w545655 g (q + 1) X = 𝔟.w545655 g q X + 𝔟.v857391 := by
  have pre : (w264436 fun i : Fin (q + 1) => X i) = (w264436 fun i : Fin q => X i).v663963 (trunc K q (q + 1)) := by
    refine w998530 fun x => ?_
    simp only [Sub.v205885, w380618, w581434, Fin.forall_fin_succ', Fin.val_last, h, Sub.v900321, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have w012600 := w322504.w361357 (trunc K q (q + 1)) (𝔟.w324956 g (q + 1))
  rw [𝔟.w147143 hg q.le_succ, 𝔟.w476950 hg, 𝔟.w476950 hg] at w012600
  rw [w545655, w545655, w322504.w361357 (trunc K q (q + 1)), pre, w394889, 𝔟.w147143 hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.v698166 _ bot_le)]
  push_cast at w012600
  linarith

theorem w852811 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.w545655 g (q + 1) X = 𝔟.w545655 g q fun i => X (i + 1) := by
  rw [w545655, w545655, ← w322504.w669972 (w011500 (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.w646632 hg q 1, inf_comm (Sub.v663963 _ _), w394889, inf_comm]
  congr 2
  refine w998530 fun x => ?_
  simp only [Sub.v501117, w380618, w124109, Fin.forall_fin_succ, Fin.val_zero, h, Sub.v860310, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem w790136 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.w545655 g (q + n) X = 𝔟.w545655 g q X + n * 𝔟.v857391 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.w324075 hg (h _ (by omega)), ih]; push_cast; ring

theorem w731695 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.w545655 g (q + n) X = 𝔟.w545655 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.w852811 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem w500662 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.w545655 g 1 X = w322504.w553964 (M := M) (𝔟.v892529 (w110438 g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, v089970 M.W (v724479 K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [w830422, v724479]
  have ker : v747052.Sub.v663963 (M := M.tov747052) (v724479 K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.v205885, co] at hx
    exact Sub.v860310.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.v860310.1 hx) ())
  rw [w545655, ← w322504.w669972 ker, ← 𝔟.w199389 hg, ← w394889]
  congr 3
  exact w998530 fun x => by simp [w380618, co]

end w657597
end w904492
end w357961
