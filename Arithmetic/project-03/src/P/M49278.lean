module
public import P.M04994

@[expose] public section

noncomputable section
namespace w387988.w898504.w589886
open Finset Real w291805
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem w098171 (μ : w403676 Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.w987722 E = ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l ∧ E ω) := by
  unfold w403676.w987722
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem w749940 (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem w931818 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem w338338 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * w754288 (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have w190203 : 0 ≤ a / m := div_nonneg ha hm.le
  have w094685 : a / m ≤ 1 := (div_le_one hm).mpr ham
  have w463900 : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos w190203 w094685
  have : m * (a / m) = a := by field_simp
  unfold w754288
  nlinarith

private theorem w113670 {q : ℝ} (hq : 0 ≤ q) : w754288 q ≤ 1 := by
  unfold w754288
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem w459346 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    w852923 μ X lam R ≤ 2 := by
  have w313712 : ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) = 1 := by
    have := w098171 μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold w403676.w987722
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) *
      w754288 (μ.w987722 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.w987722 (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := w931818 μ hμ (fun ω => lam ω = l)
          have ha := w931818 μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (w113670 (div_nonneg ha hm)) hm
      _ = 1 := by simpa using w313712
  unfold w852923
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem w098076 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.w987722 (fun ω => t < |(X ω : ℝ)|) ≤ w852923 μ X lam t := by
  have split : μ.w987722 (fun ω => t < |(X ω : ℝ)|) =
      μ.w987722 (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.w987722 (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold w403676.w987722
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.w987722 (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) *
        w754288 (μ.w987722 (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.w987722 (fun ω => lam ω = l)) := by
    intro s
    rw [w098171 μ lam]
    refine Finset.sum_le_sum fun l _ => w338338 (w931818 μ hμ _) ?_
    exact w749940 μ hμ fun ω h => h.1
  rw [split]
  unfold w852923
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem w003445 (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem w530756 (μ : w403676 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.w987722 (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold w403676.w987722
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [w003445] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem w946579 (μ : w403676 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.v359787 (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.w987722 (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold w403676.v359787 w403676.w987722
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have w181343 : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, w003445, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [w181343, Finset.card_range, w003445, mul_comm]

private def w696871 (μ : w403676 Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem w823764 (μ : w403676 Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ w696871 μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem w133620 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, v127925 μ₁ μ₂ X Y T = 0 := by
  refine ⟨w696871 μ₁ X + w696871 μ₂ Y, ?_⟩
  unfold v127925
  rw [w530756 μ₁ X _ fun ω hω => (w823764 μ₁ X hω).trans (Nat.le_add_right _ _),
    w530756 μ₂ Y _ fun ω hω => (w823764 μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem w538407 (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (w046248 : ∀ t, u t ≤ g t) (w504046 : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using w504046
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have w094173 : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((w046248 _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have w376869 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [w376869, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem w810522 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → w852923 μ₁ X lam (4 * R) + w852923 μ₂ Y mu (4 * R) ≤
        (w852923 μ₁ X lam R + w852923 μ₂ Y mu R) / 8) :
    μ₁.v359787 (fun ω => |(X ω : ℝ)|) + μ₂.v359787 (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := w696871 μ₁ X + w696871 μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (w823764 μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (w823764 μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => v127925 μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => w852923 μ₁ X lam R + w852923 μ₂ Y mu R with hg
  have hsum : μ₁.v359787 (fun ω => |(X ω : ℝ)|) + μ₂.v359787 (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [w946579 μ₁ X T hX, w946579 μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (w931818 μ₁ h₁ _) (w931818 μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (w749940 μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (w749940 μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have w313712 : ∀ (Ω : Type) (μ : w403676 Ω), μ.w249543 → ∀ E : Ω → Prop, μ.w987722 E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.w987722 E ≤ μ.w987722 (fun _ => True) := w749940 μ hμ fun _ _ => trivial
      _ = 1 := by unfold w403676.w987722; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := w313712 _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := w313712 _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, v127925]
    linarith
  have w046248 : ∀ t, u t ≤ g t := fun t =>
    add_le_add (w098076 μ₁ h₁ X lam (Nat.cast_nonneg t))
      (w098076 μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have w504046 : g R₁ ≤ 4 := by
    have := w459346 μ₁ h₁ X lam R₁
    have := w459346 μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have w421684 : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have w137697 := w538407 u g R₁ hanti hu2 w046248 w504046 w421684 T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end w387988.w898504.w589886
