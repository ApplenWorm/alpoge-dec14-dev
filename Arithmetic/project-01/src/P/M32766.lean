import P.M67198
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

theorem w418867 (e : ι ≃ κ) : v110816 b (w223589 𝔽 e) = w223589 ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← w886869, w744062, w829015, w886869]
end Regular

section Stable
variable {A : v746865} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : w322504.{0} 𝔽} (st : w558936 b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem w745902 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (w837720 𝔽 t)) = v746865.w373349 (w499643 n t) (st.e ι S) := by
  rw [st.map, w744062]

theorem w934468 (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (w223589 𝔽 e)) = v746865.v639631 (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, w418867]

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

theorem w921014 (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.v663963 (w837720 𝔽 (w788089 ι κ))) = v746865.flat (v746865.v639631 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, w744062]
  refine v747052.Sub.w998530 fun y => ?_
  simp only [v747052.Sub.v205885, w750341, w748890.w830084, w748890.w805911]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem w014303 (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (w837720 𝔽 (w179921 ι κ))) = v746865.w771921 (v746865.v639631 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, w744062]
  refine v747052.Sub.w998530 fun y => ?_
  rw [v747052.Sub.v501117, v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), w748890.w805911.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [w750341, w748890.w655294]
  · rintro ⟨x, hx, rfl⟩
    rw [w748890.w805911] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [w750341, w748890.w655294]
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

theorem w333543 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.v918804 (w499643 (Fin (finrank ℚ 𝔽)) t) (w721986.st.e ι S) = finrank ℚ 𝔽 * B.v918804 t S := by
  simp only [v746865.v918804, v746865.w868590, ← w721986.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, w585747.v918804,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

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

omit [Fintype ι] [Fintype κ] in
theorem w626249 (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(w501629 ω g k i : ℝ)| ≤ w423536 𝔽 ^ 2 * Real.exp (w836812 𝔽) * Real.exp (w168457 (g k.1 i.1)) := by
  simp only [w501629, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.w721637 _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.w671160 i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (w168457 (g k.1 i.1)) := by
    rw [w168457, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ w423536 𝔽 := (Real.exp_pos _).le
  calc w423536 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ w423536 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ w423536 𝔽 * (Real.exp (w168457 (g k.1 i.1)) * (w423536 𝔽 * Real.exp (w836812 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem w722260 [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, w168457 (g k i) ≤ c) :
    Real.log (v232916 (w501629 ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + w836812 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (w699116 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + w836812 𝔽 := by
    have := w530929 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (w501629 ω g p.1 p.2).natAbs)
  rw [v232916, hp]
  rcases Nat.eq_zero_or_pos (w501629 ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (w626249 good g p.1 p.2).trans ?_
  rw [w423536, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : v746865} (d : v622112 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : w585747 A 𝔽} (good : w826149 𝔽 ω) (w721986 : w419459 (ω := ω) B)

theorem w042385 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include w721986 in
theorem w852006 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    w721986.st.e ι (S.map (v341367 g)) = v746865.w373349 (w501629 ω g) (w721986.st.e ι S) := by
  rw [w721986.st.map, w017457 ω w721986.b_eq]

include d good w721986 in
theorem w741670 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.v968609 S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, w168457 (g k i) ≤ c) :
    d.deg (w721986.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + w848556 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (w721986.st.e ι (S.map (v341367 g))) / finrank ℚ 𝔽 := by
  have hD := w042385 (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (v341367 g) : B.M.Sub ι) = S := v747052.Sub.w998530 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := w721986.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := w721986.word ι S hS
  have h := d.w373349 (w501629 ω g) X hX (w626146 ω hg)
  rw [← w852006 w721986] at h
  have w240723 := w773256.w827549 (w501629 ω g) hX
  have hlg : w322504.w553964 X ≤ m * D := by
    refine (w322504.w367611.monotone le_top).trans_eq ?_
    rw [w322504.w038050, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w823810 : 0 ≤ Real.log (v232916 (w501629 ω g)) := Real.log_natCast_nonneg _
  have w463900 := w722260 good g c hc
  have w575453 := w126189 (w501629 ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at w575453
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have w728137 : w322504.w553964 X * Real.log (v232916 (w501629 ω g)) ≤
      m * D * (c + 8 * s + w836812 𝔽) :=
    mul_le_mul hlg w463900 w823810 (by positivity)
  have w413249 : 0 ≤ m * D := by positivity
  have w809200 : w522081 (w501629 ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact w575453.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) w413249)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold w848556
  nlinarith

include d good w721986 in
def w480001 : w122334 d B where
  deg S := d.deg (w721986.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := w537740 w721986 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (w721986.word _ S hS)) (Nat.cast_nonneg _)
  w530411 S S' hS hS' := by
    rw [w207173 w721986.st, d.reindex _ _ (v746865.w999643 (w721986.word _ S hS) (w721986.word _ S' hS')),
      d.w530411 _ _ (w721986.word _ S hS) (w721986.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [w934468 w721986.st, d.reindex _ _ (w721986.word _ S hS)]
  act g := fun S hS => by
    rw [w721986.act, d.act _ _ (w721986.word _ S hS)]
  w373349 g S hS hg := by
    have hD := w042385 (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.w373349 (w499643 (Fin (finrank ℚ 𝔽)) g) (w721986.st.e _ S) (w721986.word _ S hS) (w950796 hg)
    rw [← w745902 w721986.st, w147137, w749799, w333543 w721986, w721986.st.w553964, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := w042385 (𝔽 := 𝔽)
    have hX := w721986.word _ S hS
    have h := d.cut _ (v746865.w807091 (w223589 ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, w470952, w333543 w721986, ← w921014 w721986.st, ← w014303 w721986.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  w120347 g S c hS hg hc := w741670 d good w721986 g S c hS hg hc
  w625635 U hU := by
    rw [w721986.w196184, w748890.w195057 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(w042385 (𝔽 := 𝔽)).ne']
end Main

end w835620

theorem w471510 : w351675 := fun _A d w202920 _ _ _ω _B good w721986 =>
  ⟨w835620.w480001 d good w721986⟩

end w439130.w906888
