import P.M04220

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w591042
variable {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem w004690 (C : A.w569116 k R H N z) (v : Fin k) (a b : A.F) : C.E.v957874 v (a, b) = a - (N v : A.F) * b := by
  simp [w904492.v999155.v957874, C.E.cast v, C.w858857 v, w837720, w353126.v272779]
  ring

theorem v187697 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.w932892 ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [w004690, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem w885695 (C : A.w569116 k R H N z) {a b : A.F} (hp : C.E.w932892 (a, b)) : C.E.w932892 (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [w004690] at h ⊢
    linear_combination -h

theorem w712040 (C : A.w569116 k R H N z) : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]

theorem w856800 (s : A.v129527) (Q e : ℕ) :
    v341367 (w904492.w781849 (s, (Q : A.v129527)) e) = w904492.w781849 ((s : A.F), (Q : A.F)) e := by
  rw [v341367, w904492.w805920]
  simp

theorem w312333 (s : A.v129527) (Q e : ℕ) :
    v341367 (w904492.w271316 (Q : A.v129527) (-s) e) = w904492.w271316 (Q : A.F) (-(s : A.F)) e := by
  rw [v341367, w904492.w314081]
  simp

theorem fin (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) : A.w152852 (C.E.v892529 p) := by
  rw [← C.E.w775319 hp]
  refine ⟨(C.E.w677824.image (·.v892529 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [w904492.v999155.w567093, C.E.w515711 _ hp.1]
  exact v747052.v968609.map _ (C.E.w686196 (fun v => (C.E.fin v).2) _ _).1

theorem w155751 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) : w904492.w327685 (C.E.v892529 p) (k * R) := by
  rw [← C.E.w775319 hp, ← w712040 C]
  exact C.E.w093978 hp.1

theorem v463997 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) : (C.E.v892529 p).v463997 = ∑ v, (z v).v463997 := by
  rw [← C.E.w775319 hp, C.E.w818702 hp.1]
  simp [C.w501155]

theorem v933488 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.w915440 (j + 1) ⊓ v747052.Sub.v663963 (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.w915440 j).map (v341367 (w904492.w271316 (Q : A.v129527) (-s) j)) := by
  have hp := v187697 C hs hQ
  rw [w856800, w312333, w904492.w599708 hp.1, ← C.E.w933833 (w885695 C hp) j, v747052.Sub.v116500,
    inf_comm]

theorem w715016 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.w915440 (j + 1)).map (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) =
      (w029595 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := v187697 C hs hQ
  have idx : C.E.v498322 ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [w904492.v999155.v498322, w712040, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [w029595, C.E.w542641 hp, w856800]
  exact congrArg (fun e => (C.E.w915440 e).map (w904492.w781849 ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem w747182 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w612945 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (w322504.w553964 (C.E.w915440 j) - j * w322504.w553964 ((C.E.v892529 p).step ((k * R : ℕ) - (j : ℝ)))) =
      w225675 (C.E.v892529 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.w933723 hp.1, C.E.w775319 hp, w712040 C]
  rw [(w155751 C hp).w803044, A.v296260, mul_one, Finset.sum_sub_distrib, w747182, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end w591042

theorem w112574 : w591042 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := w591042.v187697 C hs hQ
  ⟨w591042.fin C hp, w591042.w155751 C hp, w591042.v463997 C hp,
    fun j => ⟨w591042.v933488 C hs hQ j, w591042.w715016 C hs hQ j⟩, w591042.w612945 C hp⟩

end w439130.w906888.w682013.v992012
