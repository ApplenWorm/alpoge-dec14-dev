import P.M23488
import P.M23309

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.v542217
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def w103750 : Prop := ∀ {ι : Type} (c : ℕ) (w385141 : WittVector p (w007973 K n ι)), 0 < n →
    w385141.coeff 0 ≠ 0 →
  (∀ j < n, w385141.coeff j ∈ w271546 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (w007973 K n ι)), WittVector.map (algebraMap _ _) w385141 * E = 1 →
      ∀ j < n,
    ∃ B ∈ w271546 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (w385141.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end w439130.w966260.v542217

end

end

section

noncomputable section
namespace w439130
open v896959

theorem w673368.w165908.mono {T : w673368} {J₀ Q J₁ Q₁ : ℕ} (h : T.w165908 J₀ Q) (w513829 : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.w165908 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 w513829) hJ') y
      ⟨hy.zero, hy.adm, fun v w573381 l => le_trans ?_ (hy.small v w573381 l), hy.wt, hy.w031609⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end w439130

end

end
