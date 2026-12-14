module
public import P.M03944
public import P.M02695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

section w283895
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem w340940 (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    v675756 b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [v675756, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w541696 [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    v089970 W (v675756 b (t.map (algebraMap ℚ L))) y (k, d) = v089970 W t (fun i => y (i, d)) k := by
  rw [w830422, w830422, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w340940, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end w283895

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : v747052.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w009990 (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (v747052.Sub.v361912 fun _ : D => U).map (v675756 b (t.map (algebraMap ℚ L))) = v747052.Sub.v361912 fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (v747052.Sub.v361912 fun _ : D => U).1.map (v089970 M.W _) ↔ x ∈ (v747052.Sub.v361912 fun _ : D => U.map t).1
  rw [Submodule.mem_map, v747052.Sub.v089462]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [v747052.Sub.v089462] at hy
    have h : (fun k => v089970 M.W (v675756 b (t.map (algebraMap ℚ L))) y (k, d)) = v089970 M.W t (fun i => y (i, d)) :=
      funext fun k => w541696 b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, v747052.Sub.v089462.2 fun d => hz d, ?_⟩
    funext p
    rw [w541696]
    exact congrFun (hzx p.2) p.1

theorem w125163 (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (v747052.Sub.v361912 fun _ : D => B).v663963 (v675756 b (t.map (algebraMap ℚ L))) = v747052.Sub.v361912 fun _ : D => B.v663963 t := by
  apply Subtype.ext
  ext x
  change v089970 M.W _ x ∈ (v747052.Sub.v361912 fun _ : D => B).1 ↔ x ∈ (v747052.Sub.v361912 fun _ : D => B.v663963 t).1
  rw [v747052.Sub.v089462, v747052.Sub.v089462]
  refine forall_congr' fun d => ?_
  have h : (fun k => v089970 M.W (v675756 b (t.map (algebraMap ℚ L))) x (k, d)) = v089970 M.W t (fun i => x (i, d)) :=
    funext fun k => w541696 b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem w339243 {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    v089970 W (v675756 b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, v089970 W (v675756 b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, w830422, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w830422]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [v675756, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem v322910 : w613781.ext κ ⊥ = ⊥ := by
  apply w613781.e_inj κ
  rw [w613781.w196184, v747052.Sub.w843876, map_bot]

theorem v211940 (U V : A.M.Sub κ) : w613781.ext κ (U ⊓ V) = w613781.ext κ U ⊓ w613781.ext κ V := by
  apply w613781.e_inj κ
  rw [w613781.w196184, map_inf, w613781.w196184, w613781.w196184]
  exact v747052.Sub.w110780 (fun _ => U) (fun _ => V)

theorem v329848 (U V : A.M.Sub κ) : w613781.ext κ (U ⊔ V) = w613781.ext κ U ⊔ w613781.ext κ V := by
  apply w613781.e_inj κ
  rw [w613781.w196184, map_sup, w613781.w196184, w613781.w196184]
  exact v747052.Sub.w875400 (fun _ => U) (fun _ => V)

theorem w652764 (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    w613781.ext κ' (U.map t) = (w613781.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply w613781.e_inj κ'
  rw [w613781.w196184, w613781.e_map, w613781.w196184, w009990]

theorem w771099 (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    w613781.ext κ (B.v663963 t) = (w613781.ext κ' B).v663963 (t.map (algebraMap ℚ L)) := by
  apply w613781.e_inj κ
  rw [w613781.w196184, w613781.w578560, w613781.w196184, w125163]

theorem w585549 (U : A.M.Sub κ) : w322504.w553964 (w613781.ext κ U) = w322504.w553964 U := by
  have h := w613781.w878645 (w613781.ext κ U)
  rw [w613781.w196184, w322504.w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem w768471 (U V : A.M.Sub κ) : w919496.v560712 (w613781.ext κ U) (w613781.ext κ V) = w919496.v560712 U V := by
  simp only [w919496.v560712, w322504.w230914, ← w613781.v329848, ← w613781.v211940, w613781.w585549]

theorem w918207 (S : w613781.W.M.Sub κ) (hS : w613781.W.v968609 S) : A.v968609 (w613781.e κ S) := by
  unfold w058570.v968609 at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [w613781.w645920 x a hx, w613781.w196184]
    refine v747052.v968609.v361912 fun _ => v747052.v968609.gen ?_
    simp only [w058570.v160903, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact v747052.v968609.bot _
  | inf _ _ w615803 w941401 => rw [map_inf]; exact v747052.v968609.inf w615803 w941401
  | sup _ _ w615803 w941401 => rw [map_sup]; exact v747052.v968609.sup w615803 w941401
  | map t _ ih => rw [w613781.e_map]; exact v747052.v968609.map _ ih
  | comap t _ ih => rw [w613781.w578560]; exact v747052.v968609.comap _ ih

theorem w997313 (U : A.M.Sub κ) (hU : A.v968609 U) : w613781.W.v968609 (w613781.ext κ U) := by
  unfold w058570.v968609 at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← w613781.w645920 x a hx]
    refine v747052.v968609.gen ?_
    simp only [w058570.v160903, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [w613781.v322910]; exact v747052.v968609.bot _
  | inf _ _ w615803 w941401 => rw [w613781.v211940]; exact v747052.v968609.inf w615803 w941401
  | sup _ _ w615803 w941401 => rw [w613781.v329848]; exact v747052.v968609.sup w615803 w941401
  | map t _ ih => rw [w613781.w652764]; exact v747052.v968609.map _ ih
  | comap t _ ih => rw [w613781.w771099]; exact v747052.v968609.comap _ ih

theorem v249376 (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    w613781.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (w613781.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [w613781.w652764, h]

theorem w427561 [DecidableEq κ] (S : w613781.W.M.Sub κ) :
    S = (w613781.ext (κ × D) (w613781.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply w613781.e_inj κ
  rw [w613781.e_map, w613781.w196184]
  have hX := w613781.w975706 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := v089970 A.M.W (v675756 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [v747052.Sub.v089462]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [w339243, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show v089970 A.M.W (v675756 b (b c₀ • (1 : Matrix κ κ L)))
          (v089970 A.M.W (v675756 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← w963817, ← w919850, h1, w487452, v834731]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [v747052.Sub.v089462] at hy
    rw [w339243]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem v279909 (S : w613781.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', w613781.W.v968609 S' ∧ w919496.v560712 S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (w613781.e κ S) ε hε
  refine ⟨(w613781.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    v747052.v968609.map _ (w613781.w997313 X hX), ?_⟩
  calc w919496.v560712 S _
      = w919496.v560712 ((w613781.ext (κ × D) (w613781.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((w613781.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← w613781.w427561 S]
    _ ≤ w919496.v560712 (w613781.ext (κ × D) (w613781.e κ S)) (w613781.ext (κ × D) X) := w322504.w922967 _ _ _
    _ = w919496.v560712 (w613781.e κ S) X := w613781.w768471 _ _
    _ < ε := hd

end w493996

end w883580.Field
