module
public import P.M71282

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private def w242031 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    calc ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J
        = (g⁻¹ : GL (Fin 2) (ZMod p)) * J * (g * (g⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.mul_inv, mul_one]
      _ = (g⁻¹ : GL (Fin 2) (ZMod p)) * (g * J) * (g⁻¹ : GL (Fin 2) (ZMod p)) := by
          rw [hg]; simp only [mul_assoc]
      _ = J * (g⁻¹ : GL (Fin 2) (ZMod p)) := by
          simp only [← mul_assoc]; rw [Units.inv_mul, one_mul]

private lemma w903465 {M : Type*} [Group M] {H K : Subgroup M}
    (h : ∀ x ∈ K, ∀ y ∈ K, x ∉ H → y ∉ H → x⁻¹ * y ∈ H) : H.relIndex K ≤ 2 := by
  have w424931 : ∀ a b : K, (a : M) ∈ H → (b : M) ∈ H → (a : M)⁻¹ * b ∈ H :=
    fun a b ha hb => mul_mem (inv_mem ha) hb
  let f : K ⧸ H.subgroupOf K → Bool := Quotient.lift (fun x : K => decide ((x : M) ∈ H)) (by
    intro a b hab
    have hab' : (a : M)⁻¹ * b ∈ H := by
      have := QuotientGroup.leftRel_apply.mp hab
      simpa [Subgroup.mem_subgroupOf] using this
    simp only [decide_eq_decide]
    constructor
    · intro ha
      have := mul_mem ha hab'
      simpa using this
    · intro hb
      have := mul_mem hb (inv_mem hab')
      simpa using this)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H a => ?_
    induction q₂ using QuotientGroup.induction_on with | H b => ?_
    have hq' : decide ((a : M) ∈ H) = decide ((b : M) ∈ H) := hq
    simp only [decide_eq_decide] at hq'
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    by_cases ha : (a : M) ∈ H
    · exact w424931 a b ha (hq'.mp ha)
    · exact h a a.2 b b.2 ha (fun hb => ha (hq'.mpr hb))
  calc H.relIndex K = Nat.card (K ⧸ H.subgroupOf K) := rfl
    _ ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by simp

private lemma w636670 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {x y : GL (Fin 2) (ZMod p)}
    (hx : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * x))
    (hy : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * y)) :
    x⁻¹ * y ∈ w242031 J := by
  show (((x⁻¹ * y : GL (Fin 2) (ZMod p))) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * (x⁻¹ * y : GL (Fin 2) (ZMod p))
  have hx' : J * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) = -((x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J) := by
    rw [hx, neg_neg]
  have hxi : ((x⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      -(J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
    calc ((x⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J
        = (x⁻¹ : GL (Fin 2) (ZMod p)) * J * (x * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.mul_inv, mul_one]
      _ = (x⁻¹ : GL (Fin 2) (ZMod p)) * (J * x) * (x⁻¹ : GL (Fin 2) (ZMod p)) := by
          simp only [mul_assoc]
      _ = -(((x⁻¹ : GL (Fin 2) (ZMod p)) * x) * J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [hx']; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
      _ = -(J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.inv_mul, one_mul]
  rw [Units.val_mul, mul_assoc, hy, Matrix.mul_neg, ← mul_assoc, hxi, Matrix.neg_mul, neg_neg,
    mul_assoc]

theorem w292014 (hT : w912795) (hD : w634010) {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G) ∨
      (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ (∀ a : ZMod p, a ^ 2 + J.det ≠ 0) ∧
        ∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) ∨
      ∃ (H : Subgroup (GL (Fin 2) (ZMod p))) (v : Fin 2 → ZMod p), v ≠ 0 ∧ H.relIndex G ≤ 60 ∧
        ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
  by_cases w157548 : p ∣ Nat.card G
  · rcases hT p G w157548 with ⟨v, w573381, hfix⟩ | w862524
    · exact Or.inr (Or.inr ⟨G, v, w573381, by rw [Subgroup.relIndex_self]; norm_num, hfix⟩)
    · exact Or.inl w862524
  · rcases hD p G hp w157548 with ⟨J, w592256, w557112, w513829⟩ | ⟨hidx, -⟩
    · by_cases hns : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0
      · exact Or.inr (Or.inl ⟨J, w592256, hns, w513829⟩)
      · push Not at hns
        obtain ⟨a, ha⟩ := hns
        obtain ⟨v, w573381, hfix⟩ := w481613 (by omega) w592256 w557112 ha
        refine Or.inr (Or.inr ⟨w242031 J, v, w573381, ?_, fun g hg => hfix _ hg⟩)
        refine (w903465 fun x w895189 y w986095 hx hy => ?_).trans (by norm_num)
        have hx' : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * x) :=
          (w513829 x w895189).resolve_left hx
        have hy' : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * y) :=
          (w513829 y w986095).resolve_left hy
        exact w636670 hx' hy'
    · refine Or.inr (Or.inr ⟨Subgroup.center (GL (Fin 2) (ZMod p)), Pi.single 0 1, ?_, ?_, ?_⟩)
      · intro h
        have := congrFun h 0
        simp at this
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      · intro g hg
        obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
        refine ⟨c, ?_⟩
        rw [← hc]
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end w387988.v622112
