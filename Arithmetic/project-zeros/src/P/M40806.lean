module

public import P.M21139
public import P.M27881
public import P.M65867

@[expose] public section

open scoped NNReal
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662

namespace w416202

def w601374 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem w414201 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (w601374 α γ c).det = 1 := by
  have w908846 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold w601374
  rw [w908846 α, w908846 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem w189892 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = w601374 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [w601374, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end w416202

theorem w618151 : w416202 := by
  intro hN w253493 hSB p _ _ W n ζ ξ κ hn hp hex w693142 hT hU A σ _ _ _ _ Z w a α γ i χ w713276 w512847 hw w378092
  rw [w416202.w189892]
  refine w253493 hN p W n ζ ξ κ hn hp hex w693142 hT (w416202.w601374 α γ ((p : v608917 p) ^ i * χ)) a ?_ ?_ Z w w512847 hw
  · rw [w416202.w414201 w713276]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex w693142 hT hU E a α γ i χ w713276 hE w378092

end w920300.w296662.w565755.v249888
