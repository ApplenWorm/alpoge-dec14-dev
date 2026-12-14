import P.M96061
import P.M63629
import P.M89061
import P.M97099
import P.M93413

namespace w439130.w733592.w419072

variable {K : Type} [Field K]

theorem w961601 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem v983619 (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (w523915 : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (w767388 : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (w325878 : w767388 x₀)
    (w908846 : ∀ i a e, ∃ y, w767388 y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, w767388 y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy w593853 using w908846
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have w839725 : ∀ r, w767388 (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact w325878
    · simp only [g]
      split_ifs
      exacts [w325878, hy i a e]
  have w053551 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := w593853 i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact w593853 i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, w839725 r, hg0 r, fun i => ?_⟩
  have w220495 : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (w053551 i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow w523915.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (w220495 a₀)

end w439130.w733592.w419072

namespace w439130.w733592

open w439130.V w439130.V.w052580 w419072

theorem w719953 : w865520 := by
  intro w908336 w960514 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ w423081 hbase O w257862
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, w242663, w197245⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z w501155 w833458 hc heq using fun i => w423081.2.2 i O w257862
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have w699658 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using w257862 (a : k)
  obtain ⟨u', D, w853539, w512329, w632629, w513829⟩ := w908336 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T w699658 (w840000 ι τ₀ w242663)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (w853539 i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.w107538 a y) := fun a =>
    w521763 ι (D a) (P.w107538 a) τ₀ w242663 fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, w512329 a i, w197245 a i]
      split_ifs <;> simp
  set J := v882934 D u' with w094489
  have w205146 : ι (P.w965591 u) = J := by
    rw [w094489, v882934, ← Matrix.det_transpose, w351061.Pair.w965591, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => w604902 (D a)
  obtain ⟨-, w000881⟩ := w960514 k K P.n
  obtain ⟨ev, w000881⟩ := w000881 m D'
  have w393101 : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [w479212, ← hτ' i]
    exact w512329 a i
  have w083319 : ∀ w : Fin P.n → K, v882934 D' w = v882934 D w := fun w => by
    simp [v882934, D', w479212]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (v882934 D (z i a e) / J) := fun i => by
    rw [w652939 D' ev w000881 τ w393101 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [w083319]
  have w353089 : O.valuation J ≠ 0 := (map_ne_zero _).2 w632629
  have w922698 : ∀ i a e j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := w833458 i a e j
    cases hl : w501155 i a e j with
    | none => simp
    | some w403562 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (w435171 Δ O w257862 h) _
      · simp [hw]
  have w094685 : ∀ i a e, O.valuation (v882934 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w353089)]
    exact (w513829 _ fun j => hT i a e j).1
  have w424001 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight) *
      O.valuation (v882934 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => w922698 i a e j) (pow_le_one' (w094685 i a e) _)
  refine ⟨u, ?_⟩
  have w262360 : P.w965591 u ≠ 0 := fun h0 => w632629 (by rw [← w205146, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := v983619 O Δ.w124439 c z (fun i a e j => (w501155 i a e j).elim 0 Δ.weight)
      (fun i a e => v882934 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using w424001 i a e⟩
    refine ⟨1, w262360, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [w205146, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => w632629 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, w867179, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let w767388 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j)
    have w908846 : ∀ i a e, ∃ y, w767388 y ∧ (∏ j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight) *
        O.valuation (v882934 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := w833458 i a e j
        cases hl : w501155 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some w403562 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight w403562, ⟨x, hx1, Or.inr ⟨w403562, hx, rfl⟩⟩, by simpa [hw] using w424001 i a e⟩
          replace hj := lt_of_le_of_ne (w435171 Δ O w257862 hlj) hj
          refine ⟨z i a e j ^ Δ.weight w403562, ⟨z i a e j, hj, Or.inr ⟨w403562, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (w501155 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (w094685 i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact w961601 _ (fun j' => w922698 i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight w403562) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (v882934 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 w353089)]
          exact (w513829 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(v882934 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, w986095, hy0, hy⟩ := v983619 O Δ.w124439 c z (fun i a e j => (w501155 i a e j).elim 0 Δ.weight)
      (fun i a e => v882934 D (z i a e) / J) hc w767388 (x₀ ^ Δ.level) (pow_ne_zero _ w867179)
      ⟨x₀, hx₀, Or.inl rfl⟩ w908846
    refine ⟨y, w262360, hy0, fun i => ?_, Or.inr w986095⟩
    rw [w205146, hf]
    exact hy i

end w439130.w733592
