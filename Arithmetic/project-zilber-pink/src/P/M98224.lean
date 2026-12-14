module

public import P.M33747

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w326995
open w903466 v767560 v287062

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem v607141 (S : ∀ n, v568754 K p n) (d : ∀ n, w202324 (S n).O.a (S (n + 1)).O.a)
    (w133764 : ∀ n, ∀ i ≤ n, (d n).w891620 ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : v011500 K (w921064 p)) (l : ∀ n, w202324 (S n).O.a Ω.a) (Y : ℕ → v287062 Ω.a),
      ∀ n, ∀ i ≤ n, (l n).w891620 ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := v480167 (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → w225675 (((S n).G i).f 0) = w225675 (((S i).G i).f 0) ∧
      (l n).w392085 (((S n).G i).f 0) = (l i).w392085 (((S i).G i).f 0) ∧
      (l n).w392085 (((S n).G i).h 0) = (l i).w392085 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(w133764 n i h).1, (w133764 n i h).2, hl, hl, w202324.w392085, w305770]; exact ih
  have keep : ∀ i, (l i).w746031 ((S i).G i) := fun i ↦ w329681 _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(w133764 m i hm).1,
      (w133764 m i hm).2, (w098175 ((S m).G i).w224517).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem w278748.w619630 {n : ℕ} {S : v568754 K p (n + 1)} {t : v114051} (h : w278748 S.G n t)
    {Ω : v011500 K (w921064 p)} {l : w202324 S.O.a Ω.a} {Y : ℕ → v287062 Ω.a}
    (hl : ∀ i ≤ n + 1, l.w891620 (S.G i) (Y i)) : w278748 Y n t := by
  cases t
  exacts [fun a b ↦ w092182 (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).w619630 S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem w575997 (O : v011500 K (w921064 p)) (X : v287062 O.a) (τ : ℕ → v114051) :
    ∃ (Ω : v011500 K (w921064 p)) (d : w202324 O.a Ω.a) (Y : ℕ → v287062 Ω.a), d.w891620 X (Y 0) ∧
      (∀ i j, v874542 (Y i) (Y j)) ∧ ∀ n, w278748 Y n (τ n) := by
  choose T e w133764 done using fun n (S : v568754 K p n) ↦ S.v791119
  let S : ∀ n, v568754 K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.w863753⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := v607141 S (fun n ↦ e n (S n) (τ n)) fun n ↦ w133764 n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).w619630 (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).v670676 (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end w357961.w080701.w326995
