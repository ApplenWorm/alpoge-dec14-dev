module
public import P.M65761
public import P.M71765
public import P.M56326
public import P.M77663
public import P.M23469
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w789902
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w241599 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : w131897 → w778835 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.w745515 f n m F Λ → f a τ i ≠ 0 →
      w668408 E.w E.sc m q → E.w450967 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.w348346 * ∑ j ∈ Finset.range (f a τ i), E.w726304 (w755153 f) (E.w889942 (τ, i)) (E.w134352 i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i (f a τ i))) q X)
          (E.S.v885041 (E.v911147 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := w161648 hH k
  obtain ⟨c₂, h₂⟩ := w219536 hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI w741467 w223311 w930558 w077494 hX => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w437110 : i + E.m₁ < E.w646443 := hI.w882822 a τ i w741467
  have w838541 : i < E.w646443 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.w646443 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 w838541⟩
  have hV : E.w889942 (τ, i) ∈ E.v908082 := by
    unfold v908082
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, w755153 f τ' j ≠ 0 → j + E.m₁ < E.w646443 := by
    intro τ' j h
    unfold w755153 at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.w882822 b τ' j hb
  have w790002 : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ w081952 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have w240005 : f a τ i ≤ w755153 f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have w369937 : f a τ i ≤ F := by
    calc f a τ i ≤ w755153 f τ i := w240005
      _ ≤ E.w454603 (w755153 f) (E.w889942 (τ, i)) := by
          unfold w454603
          have w304552 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.w889942 x = E.w889942 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => w755153 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) w304552
      _ ≤ F := hI.w233219 _
  have w400513 : 1 ≤ m := le_trans hI.w098468 hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.w269284 (τ, i) w838541
  set d := f a τ i with hd
  set V := E.w889942 (τ, i) with w885043
  let v : w556548 L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have w054073 : E.w740982 v = E.v500975 (w637528 τ i d) := by
    funext τ' k μ
    unfold w740982 v500975 w637528
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have w527694 : ∀ τ' j, w637528 τ i d τ' j ≤ m := by
    intro τ' j
    unfold w637528
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, w637528 τ i d τ' j ≤ w755153 f τ' j := by
    intro τ' j
    unfold w637528
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact w240005
    · exact Nat.zero_le _
  have w604799 : E.w323743 m (E.w740982 v) q := by
    rw [w054073]; exact E.w813709 _ w527694 w400513 hI.w206267 hI.w032480 w223311
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w707145 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.w768334
    calc (F : ℝ) ≤ E.Z := this.trans hI.w032480
      _ ≤ E.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
  have w561876 : E.w328791 m F (E.Z ^ k')⁻¹ (E.w740982 v) :=
    h₂ E w463963 m F v (w637528 τ i d) w400513 hI.w032480 hI.w206267 w707145 w527694 w604799.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun w054073 τ') j) μ)) (fun V' => (E.w092943 hpc V').trans (hI.w233219 V'))
  obtain ⟨hanti, -⟩ := E.w528282 (w755153 f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.w751549.le (le_trans (by norm_num) w081952))
  have w040943 : ∀ j, E.w784329 (w755153 f) V j ≤ E.g.β * E.Z := fun j =>
    (E.w097801 hI hV j).trans (hA ▸ hI.w278038)
  have w732630 : ∀ j, F ≤ j → E.w784329 (w755153 f) V j = 0 := fun j hj =>
    E.w715730 (w755153 f) hV ((hI.w233219 V).trans hj)
  have w715245 : E.w582732 (w755153 f) V (E.w134352 i) ≠ 0 := by
    unfold w582732
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero w741467) w240005)
  obtain ⟨w807648, hα0, w133474⟩ := E.w028224 (w755153 f) hf w790002 hV hnum w715245
  rw [hpo] at w133474
  have hc := h₁ E w371426 m m F q (E.w784329 (w755153 f) V) (E.w726304 (w755153 f) V (E.w134352 i)) τ i v X w400513
    le_rfl hI.w768334 hI.w032480 hI.w206267 w838541 hanti w040943 w732630
    (fun j hj => hα0 j ((hI.w233219 V).trans hj)) w807648 w133474 w604799 w561876 (E.w171800 w930558) w077494 hX
  have hsum : ∑ j ∈ Finset.range F, E.w726304 (w755153 f) V (E.w134352 i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.w726304 (w755153 f) V (E.w134352 i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ w369937]
    have e1 : ∑ j ∈ Finset.range d, E.w726304 (w755153 f) V (E.w134352 i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.w726304 (w755153 f) V (E.w134352 i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.w726304 (w755153 f) V (E.w134352 i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, w054073] at hc
  exact hc

end w920300.w541013.w789902

end
