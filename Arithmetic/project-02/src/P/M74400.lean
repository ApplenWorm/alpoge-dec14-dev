import P.M53953
import P.M67842

noncomputable section

namespace w439130.v917244
namespace w003485

open MvPolynomial Matrix w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653

theorem w920146 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : v721114 Λ x u) (hΛ : Λ ≤ Λ') : v721114 Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem w945469 {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : w718181 g' x u)
    (hg : g ≤ g') : w718181 g x u :=
  fun p hp hx => h p (w214750.v879065.w990610.w195268 hg hp) hx

theorem w490178 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : v680926 x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * v680926 x (v b) p := by
  unfold v680926
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem w920057 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, w718181 g x (v b)) : w718181 g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [w490178]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem w710331 {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (w573381 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    w048032 x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, w573381 φ l l' h]


end w003485
end w439130.v917244
