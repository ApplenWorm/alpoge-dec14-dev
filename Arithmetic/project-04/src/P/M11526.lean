module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private def w301620 (p : ℕ) : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma w162254 (p n : ℕ) :
    ((w301620 p ^ n : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![1, (n : ZMod p); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w301620, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma w586983 (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card SL(2, ZMod p) := by
  have h1 : w301620 p ^ p = 1 := by
    ext i j
    rw [w162254]
    fin_cases i <;> fin_cases j <;> simp
  have h2 : w301620 p ≠ 1 := by
    intro h
    have w254759 := congrArg (fun g : SL(2, ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
    simp [w301620] at w254759
  have hdvd := orderOf_dvd_natCard (w301620 p)
  rwa [orderOf_eq_prime h1 h2] at hdvd

private lemma w732009 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0] = u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(u 1)⁻¹; u 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![u 0, 0; u 1, (u 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma w621877 {p : ℕ} [Fact p.Prime] {v w : Fin 2 → ZMod p}
    (w573381 : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = w := by
  obtain ⟨a, ha⟩ := w732009 v w573381
  obtain ⟨b, hb⟩ := w732009 w hw
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right b a, hb]

private lemma w969459 {p : ℕ} [Fact p.Prime] (x : SL(2, ZMod p))
    (hx : ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      ∃ c : ZMod p, (x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = c • w) :
    x * x = 1 := by
  obtain ⟨c₁, h₁⟩ := hx ![1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨c₂, h₂⟩ := hx ![0, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨c₃, h₃⟩ := hx ![1, 1] (fun h => by simpa using congrFun h 0)
  have w931234 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₁ 1
  have w704676 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₂ 0
  have a₀ := congrFun h₃ 0
  have a₁ := congrFun h₃ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w931234, w704676] at a₀ a₁
  have hd : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
    rw [a₀, a₁]
  have w557112 := x.det_coe
  rw [Matrix.det_fin_two, w704676, w931234] at w557112
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, w704676, w931234]
    linear_combination w557112 + (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, w704676]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, w931234]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, w704676, w931234]
    linear_combination w557112 - (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hd

theorem w462084 (hT : w912795) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (H : Subgroup (GL (Fin 2) (ZMod p)))
    (h : H.relIndex (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p) :
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ H := by
  have hpp : p.Prime := Fact.out
  set K : Subgroup SL(2, ZMod p) := H.comap Matrix.SpecialLinearGroup.toGL with hK
  have w285144 : K.index < p := by rw [hK, Subgroup.index_comap]; exact h
  have w169734 : K.normalCore.index ∣ Nat.factorial K.index := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have w237598 : p ∣ Nat.card K.normalCore := by
    have w139292 := w586983 p
    rw [← K.normalCore.card_mul_index] at w139292
    rcases (Nat.Prime.dvd_mul hpp).1 w139292 with h1 | h1
    · exact h1
    · exact absurd ((Nat.Prime.dvd_factorial hpp).1 (h1.trans w169734)) (not_le.2 w285144)
  have w139292 : p ∣ Nat.card (K.normalCore.map Matrix.SpecialLinearGroup.toGL) := by
    rwa [Subgroup.card_map_of_injective Matrix.SpecialLinearGroup.toGL_injective]
  rcases hT p _ w139292 with ⟨v, w573381, hfix⟩ | w264725
  · exfalso
    have hsq : ∀ x ∈ K.normalCore, x * x = 1 := by
      intro x hx
      refine w969459 x fun w hw => ?_
      obtain ⟨g, hg⟩ := w621877 w573381 hw
      have hy : g⁻¹ * x * g ∈ K.normalCore := by
        simpa using K.normalCore_normal.conj_mem x hx g⁻¹
      obtain ⟨c, hc⟩ := hfix _ (Subgroup.mem_map_of_mem _ hy)
      refine ⟨c, ?_⟩
      have hc' := congrArg (fun u => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) hc
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mulVec_mulVec,
        Matrix.mulVec_smul, ← Matrix.SpecialLinearGroup.coe_mul] at hc'
      rw [show g * (g⁻¹ * x * g) = x * g by group, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, hg] at hc'
      exact hc'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p w237598
    have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      rw [pow_two]
      exact hsq x x.2))
    rw [hx] at h2
    have := Nat.le_of_dvd two_pos h2
    omega
  · intro g
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 (w264725 g)
    rw [← Matrix.SpecialLinearGroup.toGL_injective hyg]
    exact K.normalCore_le hy

end w387988.v622112
