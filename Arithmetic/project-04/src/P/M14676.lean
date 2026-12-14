import P.M92971
import P.M01073
set_option autoImplicit false
open IntermediateField E291425 w744256 w406393 w077334.w618655
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace w930540

theorem w017836 (x : ℕ) : A 0 x = w456828.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => w456828.T 99 x) x
theorem w545652 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem w761155 {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem w622040 (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [w017836, w017836]; exact w456828.w459084 le_rfl h, fun x => by rw [w017836]; exact w456828.w433651 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [w545652, w545652]; exact w761155 ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [w545652]; exact w761155 ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem w894628 (j : ℕ) : Monotone (A j) := (w622040 j).1
theorem w214441 (j x : ℕ) : x ≤ A j x := (w622040 j).2 x
theorem w283641 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := w761155 (w894628 j) (w214441 j) h h'
theorem w180749 (j a x : ℕ) : x ≤ (A j)^[a] x := w283641 j (Nat.zero_le a) le_rfl
theorem w844177 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (w283641 j h h').trans_eq (w545652 j y).symm
theorem w349825 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (w894628 j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => w844177 j (n := 1) (by omega) le_rfl) h)
theorem w162471 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : w456828.T k x ≤ A j y :=
  ((w456828.w459084 h h').trans_eq (w017836 y).symm).trans (w349825 (Nat.zero_le j) le_rfl)
theorem w875098 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact w349825 h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact w349825 e h
theorem w617383 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (w844177 j (by omega) le_rfl)
theorem w740871 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (w844177 j (by omega) le_rfl)
theorem w461592 (j x : ℕ) : x + 65536 ≤ A j x := w162471 (k := 0) (x := x) j
theorem w204339 {a x : ℕ} (j k : ℕ) (h : w456828.Le k (w456828.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (w456828.w560616 (n := k) k 0 h).trans (w162471 j)

variable {g g' : ℕ}
theorem w006661 {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : v992012 g P) : v992012 g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem w266739 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : w536890 g t → w536890 g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, w006661 e b, c⟩
theorem w536022.mono {a : w340002} (h : w536022 g a) (e : g ≤ g') : w536022 g' a := w266739 e h
theorem w536022.v509008 {a : w340002} (h : w536022 g a) : a ∈ w036667 g := subset_adjoin _ _ h
theorem w290951 (e : g ≤ g') : w036667 g ≤ w036667 g' := adjoin.mono _ _ _ fun _ h => w536022.mono h e
theorem w117227.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : w117227 y g u) (e : g ≤ g') : w117227 y g' u :=
  ⟨h.1.trans e, w266739 e h.2⟩
theorem w247931 {Ω : Type} [Field Ω] [Algebra w340002 Ω] {s : Set Ω} {u : Ω} : u ∈ w884758 s ↔ IsAlgebraic (adjoin w340002 s) u :=
  mem_algebraicClosure_iff (F := adjoin w340002 s)
section
end
end w930540
