import P.M33068
import P.M56708
import P.M29951

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 Matrix

namespace w538283

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w769101 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    w179921 κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, w179921]

theorem w478032 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem w658398 [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem w371919 (A : v166225) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ) ≤
      v747052.Sub.v663963 (w837720 A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - w837720 A.F (c • w788089 κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : v089970 A.M.W (w837720 A.F t) x = 0 := (Submodule.mem_bot A.F).1 (v747052.Sub.v205885.1 hx.2)
  refine v747052.Sub.v205885.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [w234840, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [w830422, Pi.zero_apply, w837720, Matrix.map_apply] at this
    simpa [w830422, w837720, w788089] using this
  · simp only [w830422, w837720, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w788089, one_apply]

end w538283

open w538283 in
theorem w585829 (mul : v262492.w935227) (w373349 : v262492.w593573) (proj : v262492.w869063)
    (smul : v262492.w483957) (congr : v262492.w220551) : w538283 := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change v262492.v542752 A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have w441061 : A.B.tow058570.v968609 (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) :=
    v747052.v968609.inf hS (v747052.v968609.comap _ (v747052.v968609.bot κ))
  have hmul := mul A (w179921 κ ι) g S hS
  rw [w769101, congr A g ((q : ℤ) • w788089 κ ι) _ (w371919 A t _ S),
      smul A _ _ w441061 hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have w102701 := w373349 A g (fromCols 0 1) (q : ℤ) q S hS hq' (w478032 t _)
      (w658398 ht)
  have w469651 := proj A (S.map (w837720 A.F g)) (v747052.v968609.map _ hS)
  have hrows := w748890.w126189 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := w748890.w322115 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := w748890.w081766 (Fintype.card (κ ⊕ ι))
  rw [w322504.w361357 (w837720 A.F t) S, add_mul] at w102701
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end w439130.w906888.v602443.w514021

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w439130.w906888

namespace w897541

theorem w628857 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end w897541

theorem w576162 (w868153 : w514021.w359073) : w897541 := by
  intro A k E e he hR
  have h := w868153 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := w897541.w628857 E.H E.w492462 hR
  have hsq : 0 ≤ (E.w492462 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end w439130.w906888.v602443.w237942

end

end
