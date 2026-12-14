module

public import P.M21139
public import P.M58221
public import P.M54853
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M51185

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w821288

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section w406757
variable [Fact p.Prime]

def v779946 (α γ : σ) (y : v608917 p) : Matrix σ σ (v608917 p) := 1 + Matrix.single α γ y

theorem w762734 [Fintype σ] {α γ : σ} (w713276 : α ≠ γ) (x y : v608917 p) : v779946 α γ x * v779946 α γ y = v779946 α γ (x + y) := by
  simp only [v779946, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ w713276.symm, add_zero,
    Matrix.single_add]
  abel

theorem w582815 [Fintype σ] {α γ : σ} (w713276 : α ≠ γ) (y : v608917 p) : IsUnit (v779946 α γ y) :=
  IsUnit.of_mul_eq_one (v779946 α γ (-y)) (by rw [w762734 w713276, add_neg_cancel, v779946, Matrix.single_zero, add_zero])

theorem w733904 [Fintype σ] {w : Matrix σ σ (v608917 p)} (h : IsUnit w) : w012146 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold w012146
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem w121889 {α γ : σ} (w713276 : α ≠ γ) (y : v608917 p) :
    (1 : Matrix σ σ (v608917 p)).updateRow α (Pi.single α (1 : v608917 p) + y • (Pi.single γ (1 : v608917 p) : σ → v608917 p)) =
      v779946 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [v779946, Matrix.updateRow_apply, w713276.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [v779946, Matrix.updateRow_apply, hc, Matrix.one_apply_ne w713276]
      · simp [v779946, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [v779946, Matrix.updateRow_apply, hr, Ne.symm hr]


def w212652 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem w336548 (α γ : σ) (c : ℤ) :
    (w212652 α γ c).map (Int.cast : ℤ → v608917 p) = v779946 α γ (c : v608917 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [w212652, v779946, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem w235518 [Fintype σ] {n : ℕ} (E : σ → w131897 → ZMod (p ^ n)) {α γ : σ} (w713276 : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((w212652 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [w212652, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [w212652, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem w274713 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : w499190 b l' ≤ w499190 b l := by
  unfold w499190
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def v811799 (γ : σ) (s : v608917 p) (w : Matrix σ σ (v608917 p)) : Matrix σ σ (v608917 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem w273702 [Fintype σ] (γ : σ) {s : v608917 p} (hs : IsUnit s) {w : Matrix σ σ (v608917 p)} (hw : IsUnit w) :
    IsUnit (v811799 γ s w) := by
  have e : v811799 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [v811799, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem w161167 {α γ : σ} (w713276 : α ≠ γ) (t : (w080701.w702044 p)ˣ) (z : v608917 p) :
    w419834 γ t (v811799 γ (WittVector.teichmuller p ((t⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p)) (v779946 α γ z)) =
      v779946 α γ (z * WittVector.teichmuller p (t : w080701.w702044 p)) := by
  have ht : WittVector.teichmuller p (t : w080701.w702044 p) * WittVector.teichmuller p ((t⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [w419834, v811799, v779946, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, w713276,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases w468997 : r = α
      · subst w468997; simp [w419834, v811799, v779946, Matrix.single_apply, hr, mul_comm]
      · simp [w419834, v811799, v779946, Matrix.single_apply, hr, Ne.symm w468997, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [w419834, v811799, v779946, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [w419834, v811799, v779946, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem w997725 (γ : σ) (t : (w080701.w702044 p)ˣ) :
    w419834 γ t (1 : Matrix σ σ (v608917 p)) = v811799 γ (WittVector.teichmuller p (t : w080701.w702044 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [w419834, v811799]
    · simp [w419834, v811799, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [w419834, v811799, hc]
    · simp [w419834, v811799, hc, Matrix.one_apply_ne hr]

end w406757

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n}

theorem w510785 (hU : w915736 ξ) (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : v608917 p}
    (hs : IsUnit s) {w : Matrix σ σ (v608917 p)} (hE : w369767 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (v811799 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (w733904 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem w793441 (lim : w521680) (hξ : w606012 ζ ξ) (hU : w915736 ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (w713276 : α ≠ γ) (i : ℕ) (w378092 : ∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → w131897 → ZMod (p ^ n)) (χ : v608917 p), (w369767 fun ω β => E β ω) →
      ξ E (v779946 α γ ((p : v608917 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (w733904 (w582815 w713276 _)) ?_, hξ.base E a hE]
    intro r c
    have e : v779946 α γ ((p : v608917 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (v608917 p)) r c =
        Matrix.single α γ ((p : v608917 p) ^ (i + j) * χ) r c := by
      simp [v779946]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := w320743 p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : v608917 p) ^ (i + j) * χ = (p : v608917 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (w080701.w702044 p)ˣ := Units.mk0 (t 0) h0
    set s : v608917 p := WittVector.teichmuller p ((u⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p)
    have w082701 : WittVector.teichmuller p (u : w080701.w702044 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact w082701)
    set z : v608917 p := (p : v608917 p) ^ (i + j) + (p : v608917 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : w080701.w702044 p) = (p : v608917 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := w082701
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : v608917 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := w235518 (p := p) E w713276 (i + j)
    have w745764 : w369767 fun ω β => ∑ δ, ((w212652 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((w212652 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert w550942.w440379 hE w713276 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have w684102 : ∀ m, w499190 (fun l => a (α, l)) (m + (i + j)) ≤ w499190 (fun l => a (γ, l)) m := fun m =>
      (w274713 _ (by omega)).trans (w378092 m)
    have hmid : ξ E (v779946 α γ z) a = ζ E a := by
      have e : v779946 α γ z = v779946 α γ ((p : v608917 p) ^ (i + (j + 1)) * (χ' * s)) *
          (w212652 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → v608917 p) := by
        have hz' : (p : v608917 p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : v608917 p) = z := by
          simp only [z]; push_cast; ring
        rw [w336548, w762734 w713276, hz']
      rw [e, ← hξ.pull E _ _ a hE w745764 (w733904 (w582815 w713276 _)),
        ih (j + 1) (by omega) _ (χ' * s) w745764, hF, hξ.w381272 E a α γ (i + j) 1 w713276 hE w684102]
    obtain ⟨N, -, hN⟩ := hξ.w208618 E γ hE
    have hA := hN (v811799 γ s (v779946 α γ z)) a u (w733904 (w273702 γ hs (w582815 w713276 z)))
    beta_reduce at hA
    rw [w161167 w713276, hz, w510785 hU E a γ hs hE (w582815 w713276 z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (v608917 p)) a u (w733904 isUnit_one)
    beta_reduce at hB
    rw [w997725, w510785 hU E a γ (IsUnit.of_mul_eq_one _ w082701) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end w821288

open w821288 in
theorem w992848 : w821288 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ w713276 hE w378092
  rw [w121889 w713276]
  simpa using w793441 lim hξ hU a w713276 i w378092 n 0 (by omega) E χ hE


end w920300.w296662.w565755.v249888
