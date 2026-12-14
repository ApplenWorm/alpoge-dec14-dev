import P.M82275
import P.M99564
import P.M05499
import P.M02111

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 NumberField w848704 v010040
open scoped Classical

def w537366 : Prop := w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n) (X : Frame w687479 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ w236986 w687479 K → (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → P.v542217 F X.x →
    w111095 C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (w236986 w687479 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        w308266 P X (w236986 w687479 K) l ν m

section

variable {F : Type} [Field F] {C : w285463 F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem w639407 {ν : ℕ} (h : w459834 C O ν) : w111095 C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem w318052 (h : w111095 C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem w477239 (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ w159855 g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold w159855
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem w622089 (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ w159855 g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := w477239 hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem w475851 (hg : 2 ≤ g) (s : ℝ) : w159855 g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold w159855
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem v189190 (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : v190655 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.w159855 ≤ w159855 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, w513829⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := w477239 hg s
  have w847787 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 w847787.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, w456038, w475049, w303567⟩ : ∃ κ : v190655 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ w847787.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [v190655.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, w456038, fun j hj => w475049 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 w847787
  have w747348 : κ.α ≤ α := le_of_mul_le_mul_right (w303567 ▸ f1) w847787
  have w583709 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ w847787]; linarith
  have w462446 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [w475049 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have w810668 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.w078998 w747348 2) (w456038 ▸ w462446) (by positivity) (by positivity)
  have w623347 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have w355749 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' w847787]
    rw [div_le_iff₀ hε] at w513829
    linarith
  have w331617 := mul_le_mul_of_nonneg_left w583709 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, v190655.w159855]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n g ν : ℕ} {P : w209440 F K n}
  {X : Frame w687479 K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem w216422 (h : w308266 P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : w308266 P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v w573381 hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v w573381 hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((w573381.v277543 q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v w573381 hq hq').sq⟩⟩

theorem w422145 (J : ℕ) (h : w308266 P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : w179684 P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), w216422 (ν := 0) h (by simp), by simp [v190655.w159855, v190655.z, v190655.α, v190655.ν, this]⟩

end

end w439130.w893729.w303889
