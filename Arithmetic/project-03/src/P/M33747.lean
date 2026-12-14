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
  have hb := hX.v078602 hY h (w467018 hc)
  exact ⟨hc, w512847.1.trans hb.1.symm, w512847.2.trans hb.2.symm⟩
theorem w329681 (d : w202324 a b) (X : v287062 a) (h : w530770 (d.w392085 (X.f 0)) (d.w392085 (X.h 0)) = -w225675 (X.f 0) ^ 2) :
    d.w746031 X := by
  refine w097547 ?_ ?_
  · rw [w202324.w392085, w202324.w392085, w305770, w305770, (w098175 X.w224517).1]
  · rw [h, w202324.w392085, w305770]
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
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure v568754 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : v011500 K (w921064 p)
  G : ℕ → v287062 O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, v874542 (G i) (G j)
section Snoc
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G : ℕ → v287062 a} {n : ℕ} {W : v287062 a}
def v793183 (G : ℕ → v287062 a) (n : ℕ) (W : v287062 a) (i : ℕ) : v287062 a := if i ≤ n then G i else W
theorem w461346 {i : ℕ} (h : i ≤ n) : v793183 G n W i = G i := ite_eq_left h
theorem v825385 : v793183 G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem w208638 (h : ∀ i ≤ n, ∀ j ≤ n, v874542 (G i) (G j)) (hW : ∀ i ≤ n, v874542 (G i) W) (i j : ℕ) :
    v874542 (v793183 G n W i) (v793183 G n W j) := by
  unfold v793183
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.w863753]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def w278748 {M : w322504.{0} K} {a : w696799 (w921064 p) M} (G : ℕ → v287062 a) (n : ℕ) : v114051 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → w499469 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → w970258 (G i) (G (n + 1))
private theorem w771406 {n : ℕ} (S : v568754 K p n) (W : v287062 S.O.a) (hW : ∀ i ≤ n, v874542 (S.G i) W) (t : v114051)
    (h : w278748 (v793183 S.G n W) n t) :
    ∃ (T : v568754 K p (n + 1)) (d : w202324 S.O.a T.O.a), (∀ i ≤ n, d.w891620 (S.G i) (T.G i)) ∧ w278748 T.G n t :=
  ⟨⟨S.O, v793183 S.G n W, fun i _ j _ => w208638 S.compat hW i j⟩, (w024512.v419109 _).w954380,
    fun i hi => by simp only [w461346 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem v568754.v791119 {n : ℕ} (S : v568754 K p n) (t : v114051) :
    ∃ (T : v568754 K p (n + 1)) (d : w202324 S.O.a T.O.a), (∀ i ≤ n, d.w891620 (S.G i) (T.G i)) ∧ w278748 T.G n t := by
  have idle : ∀ i ≤ n, v874542 (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := w467018 ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, v874542 (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [v287062.v660773] using (S.compat k hk l hl).smul c 1
      refine w771406 S _ (fun k hk => (hs.v670676 (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [w461346 hi, w461346 hj, v825385]
    · exact w771406 S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, w133764, hP, w785914⟩ := v807101 S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → v287062 O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at w133764 hP w785914
      have hc : ∀ k ≤ n, ∀ l ≤ n, v874542 (G k) (G l) := fun k hk l hl =>
        ((w133764 ⟨k, hk⟩).v670676 (w133764 ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', v793183 G n P, fun k _ l _ => w208638 hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [w461346 hk]
        exact w133764 ⟨k, hk⟩
      · change w970258 (v793183 G n P i) (v793183 G n P (n + 1))
        rwa [w461346 h, v825385]
    · exact w771406 S _ idle _ fun hi => absurd hi h

end w357961.w080701.w326995
