module
public import P.M58629
public import P.M50030
public import P.M89781
public import P.M52114
public import P.M88747
public import P.M68071
public import P.M67268
public import P.M17797
public import P.M70893
public import P.M32461

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w307611 (w : w883580.w178017) (P : Nat.Primes) (B : w036615) :
    w.A.w420401 P (B.top w.A.tow058570) ⊞₂ w.A.w420401 P (B.v480196 w.A.tow058570) = 0 := by
  have w512847 : B.Is (Quotient.mk'' : w131897 → Quotient B.v910903) := Setoid.ker_mk_eq B.v910903
  have htop : w.A.w420401 P (B.top w.A.tow058570) = B.top (w.A.res P) := by
    rw [w512847.top, w405871 P w512847.v807956, ← w512847.top]
  have hneg : w.A.w420401 P (B.v480196 w.A.tow058570) = B.v480196 (w.A.res P) := by
    unfold w036615.v480196 w457746
    rw [w484024, v746865.w576876 _ _ (w497121 _)]
  rw [htop, hneg, w661912]
  exact w352282.v431133 (W := w.A.res P) B

theorem w108553 (w : w883580.w178017) (B : w036615) : w225675 (B.v480196 w.A.tow058570) = w225675 (B.top w.A.tow058570) := by
  have hnt : B.v480196 w.A.tow058570 ⊞₂ B.top w.A.tow058570 = 0 := w352282.v431133 (W := w.A.tow058570) B
  have hsq : w225675 (B.v480196 w.A.tow058570) ^ 2 + w225675 (B.top w.A.tow058570) ^ 2 +
      2 * w530770 (B.v480196 w.A.tow058570) (B.top w.A.tow058570) = 0 := by
    rw [← w909958, hnt, w986523]
    ring
  have hip := w248048 (B.v480196 w.A.tow058570) (B.top w.A.tow058570)
  have w112245 : -(w225675 (B.v480196 w.A.tow058570) * w225675 (B.top w.A.tow058570)) ≤
      w530770 (B.v480196 w.A.tow058570) (B.top w.A.tow058570) := by
    linarith [neg_abs_le (w530770 (B.v480196 w.A.tow058570) (B.top w.A.tow058570))]
  have h1 : (w225675 (B.v480196 w.A.tow058570) - w225675 (B.top w.A.tow058570)) ^ 2 ≤ 0 := by nlinarith
  have h2 : w225675 (B.v480196 w.A.tow058570) - w225675 (B.top w.A.tow058570) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem w724419 (w : w883580.w178017) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : w036615) (Z : w131897 → Γ)
    (hB : B.Is Z) (w512847 : w369767 Z) (f : Γ → Δ) :
    w225675 (w851296 w.A.tow058570 (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.v807956
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc w225675 (w851296 w.A.tow058570 (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := w761826 hl
    _ ≤ H Z := w899499 hloc (w063112.w733382 Z f)
    _ = Real.log (Fintype.card Γ) := w512847.H

end w920300.v307400.w407366
