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
    v844016 vr n j ≤ card G * (card C * m) := by
  unfold v844016
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def w986759 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : w213904 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma w962796 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), w986759 h D vr n k = h + v844016 vr n j - v844016 vr (fun (_ : G) _ => D) j := by
  simp only [w986759, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, v844016, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma w344193 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    v764731 (w986759 h D vr n) = h + v844016 vr n (.last r) - v844016 vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (w986759 h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [w986759, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [v764731, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using w962796 (D := D) h vr n (.last r)

lemma w598601 (vr : C → Fin r) (n : G → C → ℕ) : w492065 H r (w986759 (H 0) D vr n) ↔ w875043 H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [w962796] at this; omega
  · have := hw ⟨j, hj⟩; rw [w962796 (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma w628720 (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * w403448 H (r + 1) (w555256 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * v668546 H D vr n : ℤ) : ℚ) := by
  have w728137 : w555256 (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (w986759 (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, w555256, AddMonoidAlgebra.single_mul_single, one_mul, w986759]
  rw [w728137, w403448, w395004, w344193, v668546]
  by_cases hw : w875043 H D vr n
  · have hle : v844016 vr n (.last r) ≤ v844016 vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(w598601 vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (w598601 vr n).1 hw, hw]

end
end w357961.v810778.w830823
