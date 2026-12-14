import P.M03862
import P.M66720
import P.M03744

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)
open w549697

private theorem w657401 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : v174850 fun _ : ι => m + 1) :
    ∑ l, w731930 p I l = Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem w176766 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : v174850 fun _ : κ => m + 1) : 2 * ∑ k, w731930 p I k ≤ index p m Γ I := by
  rw [w657401, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem w873082 : w240619 := by
  intro w862524 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [w407362 ρ x v A I' I]
  refine w333327 ρ x v A _ _ _ fun d hd => ⟨⟨w299399 hSub hΓ ρ x v A I' I d hd,
    w400680 hSub ρ x v A I' I d hd⟩, w890910 w862524 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := w299399 hSub hΓ ρ x v A I' I d hd
  have h2 := w400680 hSub ρ x v A I' I d hd
  have h3 := w176766 (p := p) hΓ I
  have h4 := w176766 (p := p) hΓ I'
  rw [w657401] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => w731930 p I a)
  have w911673 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI w911673
  generalize k * p ^ m = C at w911673 ⊢
  omega

end w439130.w078010
