module

public import P.M61182

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module w439130.w203918

namespace w673661

variable {L : Type} [Field L] [NumberField L]

theorem w459264 (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ w341241 S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem w734329 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    w341241 (S₁ ∪ S₂) ≤ w341241 S₁ + w341241 S₂ := by
  have h := finsum_mem_union_inter (f := w370835) h₁ h₂
  have h0 := w459264 (S₁ ∩ S₂)
  unfold w341241 at *
  linarith

theorem w725712 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    w341241 S₁ ≤ w341241 S₂ := by
  have hu := finsum_mem_union (f := w370835) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := w459264 (S₂ \ S₁)
  unfold w341241 at *
  linarith

theorem w423412 {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : w341241 (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, w341241 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w341241]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := w734329 (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem w618512 (hF : w762147) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : w941099 ρ x ≠ 0) : (w600003 ρ x).Finite := by
  have h : w600003 ρ x = ⋃ a, {v | w698702 v (x - v852754 ρ a) ≠ 0} := by
    ext v
    simp [w600003]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem w779431 (hF : w762147) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : w065634 ρ) :
    (w544684 ρ).Finite := by
  have h : w544684 ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ w698702 v (v852754 ρ a - v852754 ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, w573381⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, w573381⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v w573381 => w573381.2

theorem w117653 (hF : w762147) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : w065634 ρ)
    {x₀ : L} (hx₀ : w941099 ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, w941099 ρ (x i) ≠ 0) :
    w341241 (w544684 ρ ∪ ⋃ i, w600003 ρ (x i)) ≤ w341241 (w544684 ρ ∪ w600003 ρ x₀) +
      ∑ i, w341241 (w600003 ρ (x i) \ (w544684 ρ ∪ w600003 ρ x₀)) := by
  set S := w544684 ρ ∪ w600003 ρ x₀
  have hS : S.Finite := (w779431 hF ρ hρ).union (w618512 hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (w600003 ρ (x i) \ S).Finite :=
    fun i _ => (w618512 hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), w600003 ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : w544684 ρ ∪ ⋃ i, w600003 ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), w600003 ρ (x i) \ S := by
    rintro v (w573381 | w573381)
    · exact Or.inl (Or.inl w573381)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp w573381
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := w725712 (hS.union hU) hsub
  have h2 := w734329 hS hU
  have h3 := w423412 Finset.univ _ hP
  linarith

theorem w963389 {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (w802733 ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (w802733 ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [w802733, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [w802733, hi]


theorem w667718 {N k : ℕ} (h : w772194 N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem w668892 {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem w215959 {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have w222776 := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem w875037 {T U s w943200 J M w681938 D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + w943200)
    (h₃ : w943200 ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + w681938)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : w681938 ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have w404379 : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with w262948
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [w262948]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have w578897 : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have w513829 : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) w578897
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left w404379 w578897
    linarith
  have w443773 : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left w513829 hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end w673661


open w673661 in
theorem w792108 : w673661 := by
  intro w928473 w006444 w355375 w147088 hF N k e κ hN
  obtain ⟨c, hc⟩ := w355375 k
  obtain ⟨w129952, hBA, hB0⟩ := w667718 hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [w930953]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with w955801
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← w955801, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx w137697
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, w937487 ρ (x i) with w954161
  have w152520 : ∀ i, 0 ≤ w937487 ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => w152520 i
  have w646646 : 0 ≤ w127683 ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have w708344 : ∀ i, logHeight₁ (x i) ≤ w937487 ρ (x i) + l ∧
      w127683 ρ ≤ 3 * (k + 1) * (w937487 ρ (x i) + l) := by
    intro i
    have h := w928473 L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have w562577 : ∀ i, w341241 (w600003 ρ (x i) \ (w544684 ρ ∪ w600003 ρ x₀)) ≤
      (1 - δ) * w937487 ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := w006444 L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact w215959 hA hBA hl w930953 h
  have h₃ : ∑ i, w341241 (w600003 ρ (x i) \ (w544684 ρ ∪ w600003 ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * w937487 ρ (x i) + l) := Finset.sum_le_sum fun i _ => w562577 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← w954161]
        simp
  have h₄ : w341241 (w544684 ρ ∪ w600003 ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine w668892 (fun i => w937487 ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have w713276 : 0 ≤ w937487 ρ (x i) + e := add_nonneg (w152520 i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) w713276
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine w668892 (fun i => w937487 ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := w708344 i
    have w713276 : 0 ≤ logHeight₁ (x i) + w127683 ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) w713276
    have h4 : logHeight₁ (x i) + w127683 ρ + e ≤ (3 * k + 4) * w937487 ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : w127683 ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine w668892 (fun i => w937487 ρ (x i)) fun i => ?_
    linarith [(w708344 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (w937487 ρ (x i) + l) := Finset.sum_le_sum fun i _ => (w708344 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← w954161]
        simp
  have h₅ : logHeight (w802733 ρ x) ≤ w127683 ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : w802733 ρ x 0 = 1 := by simpa [w802733] using hρ.1
    have h := w147088 L (w802733 ρ x) h0
    rw [w963389] at h
    exact h
  have h₂ := w117653 hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := w875037 hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl w137697 h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : w937487 ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => w152520 i) (Finset.mem_univ 0)
  linarith [(w708344 0).1]

end w439130.w642147
