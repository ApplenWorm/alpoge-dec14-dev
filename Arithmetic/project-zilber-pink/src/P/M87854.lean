import P.M67198
import P.M17221

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

private def w239487 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem w211521 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    v110816 b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  w898840.w097704 b t

private theorem w854701 {M : w322504.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (v747052.Sub.v361912 fun _ : J => B).v663963 (Matrix.blockDiagonal fun _ : J => t) = v747052.Sub.v361912 fun _ : J => B.v663963 t :=
  v747052.Sub.ext fun x => by simp only [v747052.Sub.v205885, v747052.Sub.v089462, w898840.w710691]

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω)

private theorem v598649 : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem w743783 {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : w322504.w553964 (S ⊓ T) = w322504.w553964 S := by
    have h3 := congrArg w322504.w553964 h1
    rw [E.st.w553964, E.st.w553964] at h3
    exact mul_left_cancel₀ v598649.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (w322504.w367611 hlt).ne h2)

private theorem w792893 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.w743783.1 h.le) (E.w743783.1 h.ge)

private theorem v322910 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.w792893 (by rw [map_bot (E.st.e ι), E.w196184]; exact v747052.Sub.w843876)

private theorem v211940 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.w792893 (by rw [map_inf (E.st.e ι), E.w196184, E.w196184, E.w196184]; exact v747052.Sub.w110780 (fun _ => U) fun _ => V)

private theorem v329848 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.w792893 (by rw [map_sup (E.st.e ι), E.w196184, E.w196184, E.w196184]; exact v747052.Sub.w875400 (fun _ => U) fun _ => V)

private theorem v249376 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.w792893 (by rw [E.st.map, E.w196184, E.w196184, w211521, w898840.w069134])

private theorem w083937 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.v663963 t) = (E.ext κ U).v663963 (t.map (algebraMap ℚ 𝔽)) :=
  E.w792893 (by rw [E.st.comap, E.w196184, E.w196184, w211521, w854701])

private theorem w585549 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : w322504.w553964 (E.ext ι U) = w322504.w553964 U := by
  have h := E.st.w553964 (E.ext ι U)
  rw [E.w196184, w322504.w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ v598649.ne' h).symm

private theorem w768471 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : w919496.v560712 (E.ext ι U) (E.ext ι V) = w919496.v560712 U V := by
  rw [w919496.v560712, w919496.v560712, ← E.v329848, ← E.v211940, w322504.w230914, w322504.w230914, w322504.w230914,
    w322504.w230914, E.w585549, E.w585549]

private theorem w807979 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact S.1.smul_mem c hx

private theorem w969702 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem w545309 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (w239487 E.b ι) = S := by
  refine E.w792893 ?_
  rw [E.st.map, E.w196184]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, w573381, rfl⟩
    have key : w357961.v089970 A.M.W (v110816 E.b (w239487 E.b ι)) v =
        ∑ m, w357961.v089970 A.M.W (v110816 E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [w830422, Finset.sum_apply, v110816, w239487, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (v110816 E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.w807979 _ S)
    exact hle ⟨_, v747052.Sub.v089462.1 w573381 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, v747052.Sub.v089462.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [w830422, v110816, w239487, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), w969702, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem w918207 {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : v747052.v968609 E.B.v160903 ι S) :
    v747052.v968609 A.v160903 (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.w196184]
    exact v747052.v968609.v361912 fun _ => v747052.v968609.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact v747052.v968609.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem w997313 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : v747052.v968609 A.v160903 ι U) :
    v747052.v968609 E.B.v160903 ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact v747052.v968609.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.v322910]; exact v747052.v968609.bot _
  | inf _ _ a b => rw [E.v211940]; exact a.inf b
  | sup _ _ a b => rw [E.v329848]; exact a.sup b
  | map t _ a => rw [E.v249376]; exact a.map _
  | comap t _ a => rw [E.w083937]; exact a.comap _

private theorem w335878 {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', v747052.v968609 E.B.v160903 ι S' ∧ w919496.v560712 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (w239487 E.b ι), (E.w997313 hY).map _, ?_⟩
  calc w919496.v560712 S ((E.ext _ Y).map (w239487 E.b ι))
      = w919496.v560712 ((E.ext _ (E.st.e ι S)).map (w239487 E.b ι)) ((E.ext _ Y).map (w239487 E.b ι)) := by
        rw [E.w545309]
    _ ≤ w919496.v560712 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := w322504.w922967 _ _ _
    _ = w919496.v560712 (E.st.e ι S) Y := E.w768471 _ _
    _ < ε := hd

end w493996

theorem w791881 : w505718 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.w918207 h, fun _ _ _ h => E.w997313 h, fun _ _ S ε hε => E.w335878 S ε hε⟩

end w439130.w906888
