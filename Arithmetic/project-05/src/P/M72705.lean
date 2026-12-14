module
public import P.M52032
public import P.M58279

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w642734

theorem w763108 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end w642734

open w642734 in
theorem w335136 : w642734 := by
  intro w678242 w902584 G G' G'' w513829 hJ' hT w932139 w094007 w420806 w247499 w147258 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w w194465 hΦ hΦs
    hxw hgen w609280
  have hH : ∀ b, b ∈ Ψ.H ↔ S.v089970 σ b ∈ Ψ.H := fun b => (Ψ.w295041 σ w194465 b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := w453894 (S.v089970 σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, w070265, hq⟩ := w799815 w678242 w902584 w513829 hJ' hT w932139 w094007 w420806 w247499 w147258 S g θ hS Ω P
    o ξ T Ψ σ w194465 Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x w609280)
  obtain ⟨c, hc⟩ := w070265
  have w780477 : (S.v089970 σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have w248070 := (w763108 (S.v089970 σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.v089970 σ ^ (G'' g).factorial) x - x =
      (S.v089970 σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, w780477]
    abel
  rw [key]
  exact Ψ.H.sub_mem w248070 hxq

end w387988.w430892
