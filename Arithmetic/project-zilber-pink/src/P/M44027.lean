import P.M75483
import P.M86607
import P.M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix w063846
open Top (w559729)
open w692049 (w793557)
open w380013 (w871026 w036862)
open w692049 (w277309)
theorem w470945 : w329262 := by
  intro w103511 w623111 w594507 w394431 w809515 S w570654 D w829616
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := w570654 D w829616
  obtain ⟨c₁, -, hF⟩ := w809515 D (S.C D) g w829616
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨w725063, w557112, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 w557112
  have hX : x ∈ D.X := hm.1.1
  have w592256 : w933418.v159054 δ₀ x = x := w793189 hm hfix
  have w148330 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := w725063.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := w592256
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have w490991 : D.Hom D δ₀⁻¹ :=
    (w594507 D x hX δ₀⁻¹ w148330 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, w223204⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have w098827 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := w725208 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose w396367 w195663 w963263 using w098827
  obtain ⟨P, hP, w513159⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ w022064 δ₀, ∀ b' ∈ w022064 δ₀, w396367 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, w396367 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => w195663 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => w396367 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, w396367 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw w015246 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have w419551 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have w353008 : c + c₁ + 1 < q := by
    by_contra hle
    exact w419551 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have w578897 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (w022064 δ₀)) ha)⟩
  have w175387 : w.σ ζ = ζ := w768441 w578897 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, w135836⟩ := hE q w (by omega) hw.1 w175387
  have w644548 := hF q e w135836 (by omega)
  have w064394 : w799124 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := w926661 hm hs
    refine ⟨e.cm x hX (w217867 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (w419551 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, w725063, δ₀⁻¹, w490991, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨w095879 _ (w223204 i j).1, w095879 _ (w223204 j i).2⟩⟩, w592256, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (w022064 δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (w022064 δ₀))
          (IntermediateField.subset_adjoin ℚ (w022064 δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases w917417 : b = b'
    · rw [w917417]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have w558696 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub w558696).isAlgebraic.inv.isIntegral
      have h1 := w592089 e.v.w173738 (w963263 _ hint)
      have h2 := w229965 e.v (w419551 _ ((w513159 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 w917417)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, w119781⟩, hαx, w075391, w784412⟩ := w644548 x δ₀ w064394 x u w015246
  refine ⟨α, ⟨w119781.2.1, ?_, ?_⟩, w075391, fun z k a w333658 w579332 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := w119781
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, w424745⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : w295602 D.n ℤ, w684624 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (w095879 _ (w424745 i))
    have w225853 : ad D.L ℝ x *ᵥ w729349 (w684624 a') = 0 := by
      rw [ha']; exact w871311 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := w103511 D (S.C D) e.v.σ x u w015246 a' w225853
    suffices hs' : α *ᵥ w684624 a' = w684624 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra w713276
    have hr : (α *ᵥ w684624 a') i - w684624 a' i ≠ 0 := sub_ne_zero.2 w713276
    have hs0 : ((α *ᵥ w684624 a') i - w684624 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, w350856⟩ : ∃ r : ℚ, r = (α *ᵥ w684624 a') i - w684624 a' i := ⟨_, rfl⟩
    rw [← w350856] at hs0
    obtain ⟨M, w357003⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := w399838.Y.w588642.w309973 w357003.le
    have w646646 : 0 < M := by rw [w357003]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (w357003 ▸ h))))
    obtain ⟨w403562, A, hA⟩ := w075391 M w646646 hMq
    obtain ⟨K1, hK1⟩ := hT M i w646646
    have e1 := congrFun (congrArg (· *ᵥ w684624 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, w233916, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have w184215 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ w403562 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ w403562 * K1) := by
      rw [w350856]
      have h0 : w684624 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : w684624 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : w684624 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ w403562 * w184215
    have w512847 : ((q : ℤ) ^ w403562 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ w403562 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ w403562 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ w403562 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have w672845 : M ∣ q ^ w403562 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ w512847.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have w694830 : M ∣ r.num.natAbs := (hMq.pow_right w403562).dvd_of_dvd_mul_left w672845
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) w694830
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have w911673 : r.num.natAbs < M := by rw [w357003]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 w911673)
  · exact w784412 1 1 (Nat.coprime_one_left q) (w574266 D)
      (by show (1 : w427199 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a w333658 w579332 (by rw [Matrix.one_mul]; exact hza)
end w581521.w851932
