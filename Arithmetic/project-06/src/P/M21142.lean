import P.M67198
import P.M17221
import P.M09177

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : w322504.{0} ℚ} {N : w322504.{0} 𝔽}

private theorem w565399 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    v110816 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [v110816]
  · simp [v110816, h]

private theorem w223943 {ι κ : Type} (f : κ → ι) :
    v110816 b (w996693 𝔽 f) = w996693 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [v110816, w996693]
    · simp [v110816, w996693, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [v110816, w996693, h]

private theorem w448984 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (v747052.Sub.v361912 fun _ : n => U).map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ v747052.Sub.v361912 fun _ : n => U := by
  rw [w565399]
  exact w898840.w571837 _ U

omit [Algebra ℚ 𝔽] in
private theorem w807979 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem w083727 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace w558936
variable (st : w558936 b M N) [Nonempty n]

omit [Nonempty n] in
private theorem w975706 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (w807979 S a)

include st in
private theorem w743783 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : w322504.w553964 (S ⊓ T) = w322504.w553964 S := by
    have e := congrArg w322504.w553964 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.w553964, st.w553964] at e
    exact mul_left_cancel₀ (w083727 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (w322504.w367611 lt).ne
  · exact inf_eq_left.1 eq

private theorem w792893 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.w743783.1 h.le) (st.w743783.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem w278577 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem w274099 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = v747052.Sub.v361912 fun _ : n => U := by
  classical exact st.w069986 _ (w448984 U)

omit [Nonempty n] in
private theorem v134199 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.w069986 _ fun a => ?_
  rw [← φ.w169061]
  exact φ.mono (st.w975706 S a)

private def v973109 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (v747052.Sub.v361912 fun _ : n => U)
  monotone' U V h := st.w743783.1 (by
    rw [st.w278577 (st.w274099 U), st.w278577 (st.w274099 V)]
    exact v747052.Sub.v571246 fun _ => h)

private theorem w186305 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.v973109 ι U) = v747052.Sub.v361912 fun _ : n => U :=
  st.w278577 (st.w274099 U)

private def w180283 (φ : M.tov747052.Hom M.tov747052) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem w441326 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.w180283 φ ι S) = φ.app _ (st.e ι S) :=
  st.w278577 (st.v134199 φ S)

private def v412612 (φ : M.tov747052.Hom M.tov747052) : N.tov747052.Hom N.tov747052 where
  app ι _ :=
    { toFun := st.w180283 φ ι
      map_sup' := fun S T => st.w792893 (by simp only [map_sup, w441326])
      map_inf' := fun S T => st.w792893 (by simp only [map_inf, w441326])
      map_top' := st.w792893 (by simp only [map_top, w441326])
      map_bot' := st.w792893 (by simp only [map_bot, w441326]) }
  w169061 t S := st.w792893 (by
    show st.e _ (st.w180283 φ _ (S.map t)) = st.e _ ((st.w180283 φ _ S).map t)
    simp only [st.map, w441326, φ.w169061])
  w884161 t S := st.w792893 (by
    show st.e _ (st.w180283 φ _ (S.v663963 t)) = st.e _ ((st.w180283 φ _ S).v663963 t)
    simp only [st.comap, w441326, φ.w884161])

private theorem w997709 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.v412612 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.w441326 φ S

private def v492508 {G : Type} [Group G] (a : v747052.w696799 G M.tov747052)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 ((a.hom g).app ι S) = w322504.w553964 S) : w322504.w696799 G N where
  hom g := st.v412612 (a.hom g)
  one ι _ S := st.w792893 (by rw [w997709, a.one])
  mul g h ι _ S := st.w792893 (by simp only [w997709, a.mul])
  w553964 g ι _ S := mul_left_cancel₀ (w083727 (n := n)) (by rw [← st.w553964, ← st.w553964, w997709, hlg])

private theorem w410423 {ι : Type} [Fintype ι] (U : M.Sub ι) : w322504.w553964 (st.v973109 ι U) = w322504.w553964 U := by
  refine mul_left_cancel₀ (w083727 (n := n)) ?_
  rw [← st.w553964, w186305, w322504.w476142]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem v040355 {ι : Type} [Fintype ι] : st.v973109 ι ⊤ = ⊤ :=
  st.w792893 (by rw [w186305, v747052.Sub.w003661, map_top])

private theorem w211131 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.v973109 ι (U ⊓ V) = st.v973109 ι U ⊓ st.v973109 ι V :=
  st.w792893 (by rw [map_inf (st.e ι), w186305, w186305, w186305]; exact v747052.Sub.w110780 (fun _ => U) fun _ => V)

private theorem w717030 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (v747052.Sub.v361912 fun i => st.v973109 Unit (U i)) = v747052.Sub.v361912 fun _ : n => v747052.Sub.v361912 U := by
  rw [v747052.Sub.v288430, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.w186305, w223943]
  refine v747052.Sub.ext fun x => ?_
  simp only [v747052.Sub.w257107, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    v747052.Sub.w336600, v747052.Sub.v089462, Function.comp_apply]
  exact forall_comm

private theorem w999409 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * w322504.w553964 (⨆ i, v747052.Sub.v345744 (fun r => v r i) (st.v973109 Unit (U i))) =
      w322504.w553964 (⨆ p : κ × n, v747052.Sub.v345744 (fun r => v110816 b v r p) (U p.1)) := by
  rw [w322504.w191203, ← st.w553964, st.map, st.w717030]
  exact congrArg w322504.w553964 (w898840.w978505 b v U)

private theorem v735729 (A : w058570 ℚ) (st : w558936 b A.M N) :
    A.v660065 N (st.v973109 Unit) (st.v492508 A.act A.w610832) where
  w553964 := st.w410423
  top := st.v040355
  act g S := st.w792893 (by
    show st.e _ ((st.v412612 (A.act.hom g)).app Unit (st.v973109 Unit S)) = _
    rw [w997709, w186305, w186305, v747052.Hom.w683917])
  pair _ _ _ _ a a' := by
    rw [← w211131, w322504.w230914, w322504.w230914, w410423]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (w083727 (n := n)) (by
    rw [st.w999409, st.w999409]
    exact A.power c (v110816 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end w558936
end Stable

theorem w652110 : w195214 := by
  intro w050415 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := w050415 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (w558936.v735729 A st).v452872
           st := st
           act := fun g _ _ S => st.w997709 (A.act.hom g) S
           ext := st.v973109
           w196184 := fun _ _ U => st.w186305 U
           step := fun _ _ => rfl }⟩

end w439130.w906888
