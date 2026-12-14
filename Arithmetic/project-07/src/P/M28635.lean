module

public import P.M88508

@[expose] public section

namespace w357961.v810778.w830823
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def v844016 (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def w875043 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  v844016 vr (fun (_ : G) _ => D) j < H 0 + v844016 vr n j ∧ H 0 + v844016 vr n j ≤ H j + v844016 vr (fun (_ : G) _ => D) j

def v668546 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if w875043 H D vr n then 2 ^ (v844016 vr (fun (_ : G) _ => D) (.last r) - v844016 vr n (.last r)) else 0

lemma w126375 (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    v844016 vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def w986759 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : w213904 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma w962796 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), w986759 h D vr n k = h + v844016 vr n j - v844016 vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [w986759, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [v844016, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma w344193 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    v764731 (w986759 h D vr n) = h + v844016 vr n (.last r) - v844016 vr (fun (_ : G) _ => D) (.last r) := by
  rw [← w962796, v764731]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have w532320 : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le w532320).ne
  have h0 : 0 ≠ k := by omega
  simp [w986759, this, h0] at hk

lemma w598601 (vr : C → Fin r) (n : G → C → ℕ) : w492065 H r (w986759 (H 0) D vr n) ↔ w875043 H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [w962796] at this; omega
  · have := h ⟨j, hj⟩
    have e := w962796 (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma v443223 {X : Type} (S : Finset X) (e : X → w213904) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : w654877) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma w628720 (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * w403448 H (r + 1) (w555256 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * v668546 H D vr n : ℤ) : ℚ) := by
  simp only [v443223, w555256, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [w403448, w395004]
  change _ * (if w492065 H (r + 1) (w986759 (H 0) D vr n) then _ * (2 : ℚ) ^ (-v764731 (w986759 (H 0) D vr n)) else 0) = _
  rw [w598601, v668546, w344193]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end w357961.v810778.w830823
