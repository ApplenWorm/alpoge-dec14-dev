module

public import P.M21139
public import P.M13756

@[expose] public section

open scoped NNReal
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w920300.w296662

namespace w415993

variable {p : ℕ} [Fact p.Prime]

theorem w640085 {x : v608917 p} (hx : x.coeff 0 = 0) : (p : v608917 p) ∣ x := by
  have w441061 : x ∈ RingHom.ker (WittVector.constantCoeff : v608917 p →+* w080701.w702044 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at w441061

def w960689 {u : v608917 p} (hu : IsUnit u) : (w080701.w702044 p)ˣ :=
  (hu.map (WittVector.constantCoeff : v608917 p →+* w080701.w702044 p)).unit

theorem w847394 {u : v608917 p} (hu : IsUnit u) : (w960689 hu : w080701.w702044 p) = u.coeff 0 := by
  simp [w960689, WittVector.constantCoeff_apply]

def w972388 {u : v608917 p} (hu : IsUnit u) : v608917 p :=
  WittVector.teichmuller p (((w960689 hu)⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p) * u

theorem w574750 {u : v608917 p} (hu : IsUnit u) :
    WittVector.teichmuller p (w960689 hu : w080701.w702044 p) * w972388 hu = u := by
  rw [w972388, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem w442144 {u : v608917 p} (hu : IsUnit u) : (w972388 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, w972388, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← w847394 hu, Units.inv_mul]

theorem w054044 {u : v608917 p} (hu : IsUnit u) : (p : v608917 p) ∣ w972388 hu - 1 := by
  apply w640085
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, w442144, sub_self]

theorem w588797 {u : v608917 p} (hu : IsUnit u) : IsUnit (w972388 hu) :=
  ((w960689 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem w421785 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → v608917 p}
    (w573381 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (v608917 p)} (hw : w012146 w) : w012146 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, w573381, one_mul,
      WittVector.constantCoeff_apply]
  unfold w012146
  rw [hrows]
  exact hw

end w415993

open w415993 in
theorem w491395 : w415993 := by
  intro w188591 w377618 w214514 w313416 p _ _ W n ζ ξ κ hn hp2 hex w796801 hT A σ _ _ _ Z w a u w512847 hw hu
  classical
  set t : σ → (w080701.w702044 p)ˣ := fun α => w960689 (hu α)
  set v : σ → v608917 p := fun α => w972388 (hu α)
  have w841431 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : w080701.w702044 p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, w574750]
  have w909556 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : w080701.w702044 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have w694277 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => w588797 (hu α)
  rw [w841431, w377618 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT _ a w909556
      (fun E hE => w214514 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT E a t hE) Z _ w512847
      (w421785 (fun α => w442144 (hu α)) hw),
    w377618 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT _ a w694277
      (fun E hE => w313416 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT E a v hE fun α => w054044 (hu α)) Z w w512847 hw]

end w920300.w296662.w565755.v249888
