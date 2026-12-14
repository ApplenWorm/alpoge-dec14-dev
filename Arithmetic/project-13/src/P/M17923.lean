import P.M31223
import P.M97536
import P.M68111

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w835620

section w096838
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem w750341 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    v089970 W (w837720 R (w499643 n t)) y = fun p => v089970 W (w837720 R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [w830422, w830422, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [w837720, w499643, Ne.symm hc]) (by simp)]
  simp [w837720, w499643]

theorem w805897 (f : κ → ι) : w499643 n (w996693 ℤ f) = w996693 ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, w996693, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem w829015 (e : ι ≃ κ) : w499643 n (w223589 ℤ e) = w223589 ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, w223589, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end w096838

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem w744062 (t : Matrix κ ι ℤ) : v110816 b (w837720 𝔽 t) = w837720 ℚ (w499643 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [v110816, w837720, Matrix.of_apply, Matrix.map_apply, w499643]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem w361061 (R : Type) [CommRing R] (f : κ → ι) : w837720 R (w996693 ℤ f) = w996693 R f := w973575 (Int.castRingHom R) f

theorem w886869 (R : Type) [CommRing R] (e : ι ≃ κ) : w837720 R (w223589 ℤ e) = w223589 R e := by
  funext k i; simp [w837720, w223589, apply_ite (Int.cast : ℤ → R)]

theorem w223943 (f : κ → ι) : v110816 b (w996693 𝔽 f) = w996693 ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← w361061, w744062, w805897, w361061]

end Regular

section Stable
variable {A : v746865} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : w322504.{0} 𝔽} (st : w558936 b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem w207173 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.w530411 S') =
      v746865.v639631 (Equiv.sumProdDistrib ι κ n).symm (v746865.w550236 (st.e ι S) (st.e κ S')) := by
  have h : (S.w530411 S' : N.Sub (ι ⊕ κ)) = S.v663963 (w996693 𝔽 Sum.inl) ⊓ S'.v663963 (w996693 𝔽 Sum.inr) :=
    v747052.Sub.w998530 fun x => by
      simp only [v747052.Sub.w509559, v747052.Sub.v695908, v747052.Sub.v205885, w491894]; rfl
  rw [h, map_inf, st.comap, st.comap, w223943, w223943]
  refine v747052.Sub.w998530 fun x => ?_
  simp only [v747052.Sub.v695908, v747052.Sub.v205885, w491894, w748890.w805911, v747052.Sub.w509559]
  rfl

end Stable

theorem w470952 {A : v746865} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.v918804 (w179921 (ι × n) (κ × n)) (v746865.v639631 (Equiv.sumProdDistrib ι κ n) X) = A.v918804 (w499643 n (w179921 ι κ)) X := by
  have h : (w499643 n (w179921 ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      w179921 (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [w499643, w179921, eq_comm]
    · simp [w499643, w179921]
  rw [← h]
  exact w773256.w166677 _ _ _ _

section w626514
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem w147137 [Nonempty n] (g : Matrix κ ι ℤ) : v232916 (w499643 n g) = v232916 g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [w499643, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (w499643 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [w499643]

omit [Fintype κ] in
theorem w095428 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (w499643 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w499643, ite_mul]

omit [Fintype κ] in
theorem w950796 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (w499643 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← w095428, ← w095428, h]
  exact congrFun (hg h') i

theorem w749799 (g : Matrix κ ι ℤ) : w522081 (w499643 n g) = Fintype.card n * w522081 g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => w499643 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [w499643]
    · intro i h
      simp_all [w499643]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [w499643]
    · intro i _
      rfl
  unfold w522081
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end w626514

section w997197
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : w585747 A 𝔽} (w721986 : w419459 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include w721986

theorem w537740 (d : v622112 A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.v968609 S) : B.w752167 t S ≠ ∞ := by
  have h := d.summable (w499643 (Fin (finrank ℚ 𝔽)) t) (w721986.st.e ι S) (w721986.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.w752167 (w499643 (Fin (finrank ℚ 𝔽)) t) (w721986.st.e ι S) = finrank ℚ 𝔽 * B.w752167 t S := by
    simp only [v746865.w752167, ← w721986.tau, w585747.w752167, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end w997197

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def w501629 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem w361801 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem w017457 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    v110816 b (v341367 g) = w837720 ℚ (w501629 ω g) := by
  funext k i
  simp only [v110816, v341367, w837720, w501629, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    w361801 ω hb]

omit [NumberField 𝔽] in
theorem w439638 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (w501629 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have w573381 : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [w573381] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, w501629]

omit [NumberField 𝔽] in
theorem w626146 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (w501629 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← w439638, ← w439638, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem w126189 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    w522081 g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold w522081
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem w699116 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w530929 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ w836812 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : w826149 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : v746865} (d : v622112 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : w585747 A 𝔽} (good : w826149 𝔽 ω) (w721986 : w419459 (ω := ω) B)

theorem w042385 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end w835620

end w439130.w906888
