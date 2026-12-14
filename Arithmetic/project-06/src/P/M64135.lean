import P.M78966
import P.M90449

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w221801

variable {p : ℕ} [Fact p.Prime]

theorem w001125 {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => w910115 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem w221182 {W : w080701.w630197 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (w080701.w702044 p)) :
    dist (v568159 p (fun v => w910115 (N v : ZMod p)) u s) (v568159 p (fun v => w910115 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := w001125 hN
  refine (w080701.w228926 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem w362796 [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}
    (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → w131897 → ZMod (p ^ n)) {w w' : Matrix σ A (v608917 p)} (a : σ × Fin n → ℝ≥0) (w512847 : w369767 (fun ω α => Z α ω))
    (hw : w012146 w) (hw' : w012146 w') : w225675 (ξ Z w a) = w225675 (ξ Z w' a) := by
  have h := hR.gram Z w a a w512847 hw
  have h' := hR.gram Z w' a a w512847 hw'
  rw [w539883.w206583] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (w539883.w603083 _) (w539883.w603083 _) two_ne_zero).1 h

end w221801

open w221801 in
theorem w591511 : w221801 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s w512847 hw hinj hI hN hs
  set z : v608917 p → W.M.F := fun t => ξ Z (w771942 top bot t w) a
  set X := w225675 (ξ Z w a)
  have hX : 0 ≤ X := w539883.w603083 _
  have hzs : w225675 (z s) = X :=
    w362796 hR Z a w512847 (w682013.w530675.w698487 hinj s hw) hw
  have hex := hE Z w a top bot k N s w512847 hw hinj hI hN hs
  have hd := w221182 hN u (fun v => z (N v : v608917 p)) (w356867 s)
  have hip := w000746 (z s) (v568159 p (fun v => w910115 (N v : ZMod p)) (fun v => z (N v : v608917 p)) (w356867 s))
    (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s))
  rw [w044525 (z s), w044525 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : v608917 p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : v608917 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : v608917 p))) - w202788 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold w202788 at hex ⊢
  linarith

end w439130.w906888.w565755.w569116
