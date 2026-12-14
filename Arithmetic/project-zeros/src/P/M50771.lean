module

public import P.M51188

@[expose] public section

noncomputable section

namespace w920300.w502244.w493010

open w920300.w502244

theorem w084318 (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem w490749 (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem w419977 {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem w568472 {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (w961946 X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [w961946]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : w561867 Pl w776805 σ)

theorem w770412 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.w342685 a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [w561867.w342685, h] <;> rfl

theorem w130279 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.w342685 a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [w561867.w342685, h] <;> rfl

theorem w458598 (a : ℕ) (q : σ → ℕ) (i : w776805) : e.w342685 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [w561867.w342685, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem w079485 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.w779102 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [w561867.ex, h] <;> rfl

theorem w018129 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.w146183 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [w561867.ex, h] <;> rfl

theorem w734297 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (i : w776805) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [w561867.ex, Equiv.symm_apply_apply]

theorem w505292 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (X : Box (e.w342685 a q)) (π : Pl) :
    e.w146183 a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (w130279 e a q π)
  have w157548 : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, w157548] at hm
  unfold w561867.w146183
  omega

theorem w005239 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (X' : Box (e.w342685 a Q))
    (D : Box (e.w342685 a q)) (π : Pl) (w974735 : (X' (e.up π)).val + (D (e.up π)).val < e.w342685 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.w342685 a Q (e.lo π)) :
    ((e.w146183 a (w961946 X' D) π : ℕ) : ℤ) = e.w146183 a X' π +
      ((e.w146183 a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (w490749 (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [w561867.w146183, w568472 X' D _ w974735, w568472 X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem w488937 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have w974735 := congrFun hXY (e.up π)
    rw [w018129, w018129] at hlo
    rw [w079485, w079485] at w974735
    have w800715 : e.w146183 a X π = e.w146183 a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (w505292 e ha X π), ZMod.val_natCast_of_lt (w505292 e ha Y π)] at h
    have w130709 : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := w800715
    obtain ⟨hxy, w245098⟩ := w419977 ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) w130709
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.w779102 a w X π + (X (e.lo π)).val + w * (e.w146183 a X π : ℤ) := by
      unfold w561867.w779102; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.w779102 a w Y π + (Y (e.lo π)).val + w * (e.w146183 a Y π : ℤ) := by
      unfold w561867.w779102; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, w800715]
      push_cast
      rw [w974735]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have w815779 : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (w770412 e a q π)
    have w388665 : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (w770412 e a q π)
    have w157548 := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul w815779),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul w388665)] at w157548
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [w157548, w245098]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have w759487 := congrFun hXY (e (Sum.inr j))
    rw [w734297, w734297] at w759487
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (w458598 e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (w458598 e a q j)
    have h := congrArg ZMod.val w759487
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem w623506 {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) :
    Fintype.card (Box (e.w342685 a q)) = Fintype.card (Box q) := by
  letI : Fintype w776805 :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.w342685 a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.w342685 a q (e.up π) * e.w342685 a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [w770412, w130279, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => w458598 e a q j

end w920300.w502244.w493010
