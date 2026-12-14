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
  obtain ⟨Ω, l, comm, hip⟩ := v480167 (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, w225675 (((S n).G i).f 0) = w225675 (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(w133764 n i hn).1, w202324.w392085, w305770, ih]
  have w990904 : ∀ i, (l i).w746031 ((S i).G i) := fun i =>
    w329681 _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(w133764 n i hn).1, (w133764 n i hn).2, by rw [← norm i n hn]; exact (w098175 ((S n).G i).w224517).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (w990904 i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact w753386 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (w133764 n i hn).1, comm], by rw [ih.2, (w133764 n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem w278748.w619630 {n : ℕ} {S : v568754 K p (n + 1)} {t : v114051} (h : w278748 S.G n t) {Ω : v011500 K (w921064 p)}
    {l : w202324 S.O.a Ω.a} {Y : ℕ → v287062 Ω.a} (hl : ∀ i ≤ n + 1, l.w891620 (S.G i) (Y i)) : w278748 Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => w092182 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).w619630 S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem w575997 (O : v011500 K (w921064 p)) (X : v287062 O.a) (τ : ℕ → v114051) :
    ∃ (Ω : v011500 K (w921064 p)) (d : w202324 O.a Ω.a) (Y : ℕ → v287062 Ω.a), d.w891620 X (Y 0) ∧
      (∀ i j, v874542 (Y i) (Y j)) ∧ ∀ n, w278748 Y n (τ n) := by
  choose next d w133764 done using fun n (S : v568754 K p n) => S.v791119 (τ n)
  let S : ∀ n, v568754 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.w863753⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := v607141 S (fun n => d n (S n)) fun n => w133764 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).w619630 (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).v670676 (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end w357961.w080701.w326995
