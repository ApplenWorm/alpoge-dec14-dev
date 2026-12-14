module
public import P.M47732
public import P.M90396
public import P.M04769
public import P.M92972
public import P.M52460
public import P.M45220
public import P.M36977

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w703493

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v811615 w920300.v468098.w784141

variable {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def w174856 (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (w386538 Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (v426013.w404753 β r h₀ a.1.1).1), a.1.2.2), (v426013.w404753 β r h₀ a.1.1).2)
  invFun x := (((v426013.w404753 β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem w445838 (hN : v037641 h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (w174856 β r h₀ N₂ Φ a) =
      w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show w079898 h₀ (w934859 (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (v426013.w404753 β r h₀ t).1), (v426013.w404753 β r h₀ t).2) = _
  rw [w742409 hN φ (Fin.rev s) (v426013.w404753 β r h₀ t).1 (v426013.w404753 β r h₀ t).2]
  unfold w771498.w323308 w771498.w928885 v426013.w137773
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem w060592 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 20) :
    Real.exp ((w771498.w355499 η : ℝ) * η) ≤ 2 := by
  have h1 : ((w771498.w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold w771498.w355499
    exact Int.ceil_lt_add_one _
  have h2 : (w771498.w355499 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((w771498.w355499 η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((w771498.w355499 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have w643135 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [w643135] at h5
  linarith

theorem w593891 {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem w102435 (P : w189047) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ w189047.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (w593891 hη k)

theorem w792203 {P : w189047} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 20) (m : ℕ) :
    w189047.wt P η m 0 (w771498.w355499 η) ≤ m := by
  have hK : (0 : ℤ) ≤ w771498.w355499 η := by
    unfold w771498.w355499
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : w189047.wt P η m 0 (w771498.w355499 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (w771498.w355499 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold w189047.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (w593891 hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, v493898.w279984.w478601.w305351 η _ hK] at h1
  have h2 := w060592 hη w387727
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((w771498.w355499 η : ℝ) * η))]

theorem w340907 (hN : v037641 h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : v568754 w sc h η (w079898 h₀ fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (v568754 w sc h η (w771498.w323308 r fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := w166959 (w174856 β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := v568754.w884142 (funext fun a => w445838 hN a) s'
  exact ⟨s''⟩

theorem w063784 (hN : v037641 h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α).v364617 r 0
        (w771498.w355499 η) ∧
      0 ≤ w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0
        (w771498.w355499 η) ∧
      w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0
        (w771498.w355499 η) ≤ r := by
  have hη := hN.w890138
  have w387727 : η ≤ 1 / 20 := by
    have := hN.w551512
    have := hN.w496059
    linarith
  have w112801 : (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α).v364617 r 0
      (w771498.w355499 η) := by
    have h := w815488 h₀ (P := fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1)
      (fun p => w437411 hN p.1) (w174856 β r h₀ N₂ Φ α)
    rwa [w445838 hN α] at h
  exact ⟨w112801, w102435 _ hη r _, w792203 w112801.2.1 hη w387727 r⟩

theorem w049680 (hN : v037641 h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η) ≤
      ∑ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0
            (w771498.w355499 η) +
        r * Fintype.card (w386538 Φ β r × Fin N₂) := by
  have hη := hN.w890138
  have w387727 : η ≤ 1 / 20 := by
    have := hN.w551512
    have := hN.w496059
    linarith
  have hK : (0 : ℤ) ≤ w771498.w355499 η := by
    unfold w771498.w355499
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := w060592 hη w387727
  have w348334 : ∀ p : w386538 Φ β r × Fin N₂, (w934859 (β := β) h η p.1).v364617 r 0 (w771498.w355499 η) :=
    fun p => w437411 hN p.1
  have hP1 : ∀ p : w386538 Φ β r × Fin N₂, ∀ j k, w934859 (β := β) h η p.1 j k ≤ 1 := fun p => (w348334 p).2.1
  have w424931 : ∀ p : w386538 Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η) ≤
      ∑ l : Fin (2 ^ h₀), w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (p, l)) η r 0
        (w771498.w355499 η) + r := by
    intro p
    have h1 := w405872 h₀ (m := r) (k₀ := 0) (k₁ := w771498.w355499 η)
      (P := fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) hP1 η p
    have h2 := w505020 h₀ (P := fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1)
      w348334 hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((w771498.w355499 η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => w424931 p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (w386538 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) x) η r 0 (w771498.w355499 η) =
      ∑ p : w386538 Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (p, l)) η r 0 (w771498.w355499 η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (w174856 β r h₀ N₂ Φ a)) η r 0
          (w771498.w355499 η) =
      ∑ x : (w386538 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) x) η r 0 (w771498.w355499 η) :=
    Equiv.sum_comp (w174856 β r h₀ N₂ Φ)
      (fun x => w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) x) η r 0 (w771498.w355499 η))
  have w694113 : ∑ a : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        w189047.wt (w079898 h₀ (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (w174856 β r h₀ N₂ Φ a)) η r 0
          (w771498.w355499 η) =
      ∑ a : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) a) η r 0
          (w771498.w355499 η) :=
    Finset.sum_congr rfl fun a _ => by rw [w445838 hN a]
  linarith

end w920300.v468098.w167928.w703493
