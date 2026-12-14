import P.M41489
import P.M87227
import P.M40961

set_option autoImplicit false
noncomputable section
namespace w858682.w542701
end w858682.w542701
namespace w438756.w542701
open w858682 w858682.w542701
variable [v139598]
open MvPolynomial w438756.M
open w740347 (w387038)
open w456828.C (w676138)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : w846000) (σ : w681938 M κ δ) (b : Fin σ.s → K)

theorem w319752 (P : w387038 (κ + 1) K) : w117276 (map (algebraMap K L) P) = map (algebraMap K L) (w117276 P) := by
  rw [w117276, w117276, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem w069134 (P : w387038 (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [w681938.π, w681938.π, v424999, v424999, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem w357546 {N d : ℕ} (u : w213904 N d → Fin σ.s) : w676138 ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (w676138 (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem v501117 {P : w387038 M K} {Q} (e : Q = map (algebraMap K L) P) : σ.v251885 (algebraMap K L ∘ b) Q ↔ σ.v251885 b P := by
  simp only [e, w681938.v251885, w357546 fr, w319752, ← map_bind₁, v456779]
theorem w528889 (P : w387038 M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => w357546 fr σ b _)
theorem v706521 (h : σ.w947202 (algebraMap K L ∘ b)) : σ.w947202 b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  w403806 := (w863021 (L := L) (by rw [← w319752, ← w357546 fr]; exact h.w403806)).irreducible
  del := (v501117 fr σ b (map_X _ _).symm).not.1 h.del
  w074208 j := v456779 (L := L).1 (by simpa only [map_sub, map_mul, map_X, w357546 fr, w319752] using h.w074208 j)
  on := (v501117 fr σ b (by rw [← w528889 fr, ← w069134, ← w357546 fr])).1 h.on
  eq i := (v501117 fr σ b (by rw [← w528889 fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← w069134, ← w069134, ← w357546 fr, ← w357546 fr])).1 (h.eq i)
  off := (v501117 fr σ b (by rw [← w528889 fr, map_mul (map _), map_X, ← w069134, ← w357546 fr])).not.1 h.off
  w234448 i := (v501117 fr σ b (by simp only [w681938.w823596, w681938.F, map_sub, map_pow, map_sum, map_mul, map_X, w357546 fr])).1 (h.w234448 i)
theorem w281695 : w797647 := fun M κ δ σ Ω _ _ β w085426 => by
  have h := v706521 fr σ β (w085426 (AlgebraicClosure Ω))
  have p := h.w403806.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (w603763 (w117276 (σ.H β)) fun i => w117276 (σ.A β i)), ⟨fun _ => hom, fun _ _ => w482005⟩, fun L _ _ => ?_,
    w220956 p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.w074208,
    fun P => v357690 p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (w482005 ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.w234448 i)⟩
  · rw [w355484, ← w319752, ← w357546 fr]
    refine v113605 (v706521 (L := AlgebraicClosure L) fr σ _ ?_).w403806.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact w085426 _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [w681938.v251885, bind₁_X_right]

end w438756.w542701
