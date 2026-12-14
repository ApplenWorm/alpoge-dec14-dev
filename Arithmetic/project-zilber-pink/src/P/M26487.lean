import P.M10003
import P.M66407

set_option autoImplicit false
noncomputable section
namespace w837530.w450164
open Matrix w581521 w581521.L w581521.w234091 w399838 w399838.K
open w399838.w276988 (w899648 w763140)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : w063846}
theorem w101306 (l1 : w810138.v804937) (w285968 : w810138.w129794) (pt : w174642.w188430) (on : w174642.w242089) {k : ℕ} (l : k ≤ R) (s : w524132 R) :
    ∃ (G : w063846) (ρ : w295602 G.n ℚ →ₗ[ℚ] w810138.v460876 k ℚ) (π : _), w568521 G ρ π ∧ w224615 G (A 74 R) ∧ ∀ i, w599178 (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, w747348, c1⟩ := w236753.w475519 k
  obtain ⟨y, m, π, t⟩ := w236753.w363979 l1 w285968 pt on h
  have : w219439 (w975141 s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, w823203, w748634⟩ : ∃ T, w524132 T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(w975141 s).v836415 9, (w975141 s).w774495 9, o097893 (w975141 s) _ 9, o097893 (w975141 s) _ 9, o097893 (w975141 s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := w276988.w450164.w346272 ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := w763140 a w748634
  replace w748634 := (P.w214441 65 T).trans w748634
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, w915505 o⟩, w236753.v153280 ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (w770728 o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans w748634, ⟨n1.trans (t1.trans w748634), fun i j l => c ((c1 i j l).trans (t2.trans w748634))⟩, a⟩, fun i p q =>
      (congrArg (w123946 Z) (congrFun₂ (w236753.w875959 i) p q)).mpr (w060607.w511838 (c ((w747348 i p q).trans (w823203.trans w748634))) (P.v224196 (t0.trans w748634)))⟩
end w837530.w450164
