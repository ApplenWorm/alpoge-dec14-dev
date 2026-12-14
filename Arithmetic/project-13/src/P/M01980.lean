import P.M56630
import P.M07785
import P.M54562

open scoped NNReal BigOperators

namespace w439130.E.v902892.w727035.w766312
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w065923 (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, w499190 a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold w075803.w499190
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem w948958 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    v296260 n κ a = κ * ∑ l ∈ Finset.range n, (w499190 a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (w065923 n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, w075803.v296260, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w074396 : w938508 := by
  intro n κ a a' hκ w281353
  simp only [w948958]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (w499190 a l : ℝ) - w499190 a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (w281353 l).1)
  have h1 : ∀ l ∈ Finset.range n, (w499190 a l : ℝ) - w499190 a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (w281353 l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((w499190 a l : ℝ) - w499190 a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem w328941 (hoff : w780269) : w134188 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.w932892 (v385319 s) := hoff F s hs
  have w492462 : F.E.w492462 = k * ρ := by
    simp only [w904492.v999155.w492462, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨v746865.w893040 F.E.tov999155 F.E.fin (v385319 s), ?_, ?_, ?_⟩
  · have h := w668174.w093978 F.E off
    rw [w492462] at h
    exact h
  · show (F.E.v892529 (v385319 s)).v463997 = k * y.v463997
    rw [w668174.w818702 F.E off]
    have e : ∀ v, (F.E.z v).v463997 = y.v463997 := fun v => by
      rw [F.w501155 v]
      exact w058570.w882102 A.tow058570 (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.w688688 F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.w501155 v]
      exact d.w316874 (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w492462,
        F.w634693] at h
    show d.D (F.E.v892529 (v385319 s)) ≤ _
    unfold w194980.v764731
    push_cast at h ⊢
    linarith

end w439130.E.v902892.w727035.w766312
