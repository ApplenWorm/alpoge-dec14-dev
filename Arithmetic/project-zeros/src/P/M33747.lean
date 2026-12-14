module

public import P.M94964

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w326995
open w903466 v767560 v287062

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
theorem w092182 {d : w202324 a b} {X Y Z : v287062 a} {X' Y' Z' : v287062 b} (h : w499469 X Y Z)
    (hX : d.w891620 X X') (hY : d.w891620 Y Y') (w512847 : d.w891620 Z Z') : w499469 X' Y' Z' := by
  have hc := (hX.v670676 hY h.1).1
  have hs := hX.v078602 hY h (w467018 hc)
  exact ⟨hc, w512847.1.trans hs.1.symm, w512847.2.trans hs.2.symm⟩
theorem w329681 (d : w202324 a b) (X : v287062 a)
    (h : w530770 (d.w392085 (X.f 0)) (d.w392085 (X.h 0)) = -w225675 (X.f 0) ^ 2) : d.w746031 X :=
  w097547 (by rw [w202324.w392085, w202324.w392085, w305770, w305770, (w098175 X.w224517).1])
    (by rw [h, w202324.w392085, w305770])
end Images

inductive v114051 : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty v114051 := ⟨.adj 0⟩
theorem w594552 : ∃ τ : ℕ → v114051, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat v114051
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure v568754 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : v011500 K (w921064 p)
  G : ℕ → v287062 O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, v874542 (G i) (G j)
section Snoc
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G : ℕ → v287062 a} {n : ℕ} {W : v287062 a}
def v793183 (G : ℕ → v287062 a) (n : ℕ) (W : v287062 a) (i : ℕ) : v287062 a := if i ≤ n then G i else W
theorem w461346 {i : ℕ} (h : i ≤ n) : v793183 G n W i = G i := ite_eq_left h
theorem v825385 : v793183 G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem w208638 (h : ∀ i ≤ n, ∀ j ≤ n, v874542 (G i) (G j)) (hW : ∀ i ≤ n, v874542 (G i) W)
    (i j : ℕ) : v874542 (v793183 G n W i) (v793183 G n W j) := by
  unfold v793183; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.w863753]
private theorem w259647 {X Y : v287062 a} (h : v874542 X Y) (s : ℝ≥0) : v874542 (s • X) Y :=
  ⟨Y.w224517.w426290 h.1 s, Y.w224517.w426290 h.2.1 s, Y.w224517.w426290 h.2.2.1 s,
    Y.w224517.w426290 h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def w278748 {M : w322504.{0} K} {a : w696799 (w921064 p) M} (G : ℕ → v287062 a) (n : ℕ) : v114051 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → w499469 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → w970258 (G i) (G (n + 1))
private theorem w771406 {n : ℕ} (S : v568754 K p n) (W : v287062 S.O.a) (hW : ∀ i ≤ n, v874542 (S.G i) W)
    (t : v114051) (h : w278748 (v793183 S.G n W) n t) : ∃ (T : v568754 K p (n + 1)) (d : w202324 S.O.a T.O.a),
      (∀ i ≤ n, d.w891620 (S.G i) (T.G i)) ∧ w278748 T.G n t :=
  ⟨⟨S.O, v793183 S.G n W, fun i _ j _ => w208638 S.compat hW i j⟩, (w024512.v419109 _).w954380,
    fun i hi => by dsimp only; rw [w461346 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem v568754.v791119 {n : ℕ} (S : v568754 K p n) (t : v114051) : ∃ (T : v568754 K p (n + 1)) (d : w202324 S.O.a T.O.a),
    (∀ i ≤ n, d.w891620 (S.G i) (T.G i)) ∧ w278748 T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine w771406 S (v287062.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((w467018 hc).v670676 (w259647 (S.compat i hij.1 k hk) _)
          (w259647 (S.compat j hij.2 k hk) _)).symm
      · rw [v825385, w461346 hij.1, w461346 hij.2]; exact w467018 hc
    · exact w771406 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, w256073⟩ := v807101 S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).v670676 (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.w863753]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact w256073
    · exact w771406 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end w357961.w080701.w326995
