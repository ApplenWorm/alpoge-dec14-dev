module
public import P.M39842
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)
open w439130.w966260.w930355.w161731

namespace w235869

variable {σ K : Type} [Field K] (y : σ → K)

def w672000 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem w503805 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (w672000 y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w672000]
  | add p q hp hq => simp_all [w672000]
  | mul_X p n hp => cases n <;> simp_all [w672000]

theorem w487068 (P : MvPolynomial (Option σ) ℤ) :
    w672000 y (pderiv none P) = (w672000 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w672000]
  | add p q hp hq => simp_all [w672000]
  | mul_X p n hp => cases n <;> simp_all [w672000, Derivation.leibniz] <;> ring

theorem w507556 (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    w672000 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (w672000 y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w487068, ih]

theorem w374053 {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      w526300 ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * w526300 P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(w585398 _ i).trans ih.1, (w312832 _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * w526300 P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * w526300 P := by ring

theorem w698522 {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem w642000 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end w235869

open w235869 in
theorem w435100 : w235869 := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨w795580, w239942⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := w672000 T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have w190203 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have w432456 : q.IsRoot f := by rw [Polynomial.IsRoot, hq, w503805]; exact hPf
  set m := q.rootMultiplicity f with w358442
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos w190203).mpr w432456
  have w713276 : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [w358442, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f w190203)
  have w171211 : m ≤ c := by
    have w319650 : m ≤ q.natDegree := by
      by_contra h
      exact w713276 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine w319650.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans w795580
  have w240261 : size (L + 1) = c * c := w642000 L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, v721114 X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := w374053 none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [w240261]
    calc P.totalDegree ^ k * w526300 P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left w795580 k) w239942
      _ ≤ X ^ (c * c) := w698522 hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := w374053 none P (m - 1)
    refine ⟨(w585398 _ o).trans (by omega), (w312832 _ o).trans ?_⟩
    rw [w240261]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * w526300 P) := Nat.mul_le_mul (h1.trans w795580) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left w795580 _) w239942)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := w698522 hX hc1 w171211
  · rw [← w503805, w507556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← w358442]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← w503805,
      w507556, Nat.succ_eq_add_one,   hsucc]
    exact w713276

end w439130.V.w121505
