import P.M67385
import P.M01710
set_option autoImplicit false

namespace w464343.Z
open MvPolynomial hiding funext
open w955610 E291425 w740347 w740347.Y w456828 w456828.C w858682 w858682.Z Matrix
open Module (finrank)
attribute [local irreducible] w731930

theorem w084324 {i c : ℕ} {f : ℕ → ℕ} (b : w488775 i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (w341392 _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (w765902 0 _)).trans (w701392 0 x)))
theorem w366689 (k : ℕ) : k ≤ w499190 k := w285617 (Nat.zero_le _) le_rfl
theorem w232604 {k : ℕ} (h : 2 ≤ k) : (T 50 k * w499190 k + 2) * W (w499190 k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ w499190 (n + 2) := w285617 (Nat.zero_le _) le_rfl
  have b : w488775 5 _ fun x => T 3 (W (w499190 x)) := (w037137 (by omega) 3).comp (w488775.comp (c := 17) (f := W) (fun x => (w052647 x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (w052647.v858917 (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((w560616 3 0 (.mul (.add (.mul (.v570375 (w718892 0 (w059462 50 l))) (.v570375 (w718892 0 (w567125 _)))) .v952775) (.v570375 (w433651 0 _)))).trans
    (w084324 b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem w006725 {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (w433651 1 _).trans (w567125 (T 1 (ack 7 (m + 3))))
  replace l := l.trans (w555204 (w560616 1 0 (.add (.v570375 (w718892 0 a)) (.v570375 (w433651 0 _))) le_rfl))
  refine ((w560616 3 0 (.mul (.v570375 (w718892 0 w)) (.pow (.v570375 (w718892 0 (d.trans (a.trans w)))) (.v570375 (w718892 0 l))))).trans
    (w084324 ((w037137 (by omega) 3).comp (w052647.comp (w037137 (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end w464343.Z
