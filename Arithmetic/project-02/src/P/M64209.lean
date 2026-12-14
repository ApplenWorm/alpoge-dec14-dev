module

public import P.M91773
public import P.M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w257410
open v747052 v747052.Sub
variable (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev w247121 (φ : ℝ) (ι : Type) [Fintype ι] : T.tov747052.Sub ι := T.w857491 φ (T.o.pow ι)

theorem w535229 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem w909028 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
theorem w271564 (φ : ℝ) : w247121 T φ ι = (T.shift (-φ) ι ⟨_, T.w217317 ι⟩).1 := T.w056433 φ ⟨_, T.w217317 ι⟩
theorem w559724 (ϑ φ : ℝ) : T.w857491 ϑ (w247121 T φ ι) = w247121 T (ϑ + φ) ι := by
  rw [w271564, w271564, T.w056433, ← T.shift_add, neg_add]
theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') : w247121 T φ' ι ≤ w247121 T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.w217317 ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.w217317 ι⟩ from
    (T.w415033 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [w271564, w271564]
  exact this
theorem w594099 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (w247121 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.w067730 φ ι ⟨_, T.w217317 ι⟩ (T.shift (-φ) ι ⟨_, T.w217317 ι⟩)
  rw [← T.shift_add, add_neg_cancel, w535229, (T.w415033 φ ι h).2] at this
  rw [w271564, this]

variable {T}
theorem w565875 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ w247121 T φ ι) (Y ⊔ w247121 T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.w650781 _ _ _)
  rw [T.w317171 X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.w899563 (X ⊔ _), sup_sup_distrib_right X Y]
theorem w733473 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ w247121 T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.w317171 X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.w644840 (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem w005440 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ w247121 T φ ι = Y ⊔ w247121 T φ ι) : X = Y :=
  le_antisymm (w733473 hX hY fun φ _ => h φ ▸ le_sup_left) (w733473 hY hX fun φ _ => h φ ▸ le_sup_left)
theorem w069507 (ϑ φ : ℝ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) :
    T.w857491 ϑ X ⊔ w247121 T φ ι = (T.shift (-ϑ) ι ⟨_, T.w830435 (φ - ϑ) X hX⟩).1 :=
  (T.w774946 ϑ φ X hX).trans (T.w056433 ϑ ⟨_, T.w830435 (φ - ϑ) X hX⟩)
theorem w530617 (ϑ : ℝ) {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.w857491 ϑ X) (T.w857491 ϑ Y) = T.rel X Y := by
  rw [w565875 (T.w647272 ϑ X hX) (T.w647272 ϑ Y hY), w565875 hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ w247121 T φ ι) (Y ⊔ w247121 T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [w069507 ϑ φ hX, w069507 ϑ φ hY, T.w067730]
  rfl
theorem w512231 (ϑ : ℝ) {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.w857491 ϑ X ≤ T.w857491 ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← w530617 ϑ hX hY, T.w644840 h]),
    fun h => T.strict (by rw [w530617 ϑ hX hY, T.w644840 h])⟩
theorem w831405 (ϑ : ℝ) : T.w857491 ϑ (⊥ : T.tov747052.Sub ι) = ⊥ :=
  w005440 (T.w647272 ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.w774946 ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, w559724, add_sub_cancel]
theorem w157954 (ϑ w769879 : ℝ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) : T.w857491 ϑ (T.w857491 w769879 X) = T.w857491 (ϑ + w769879) X :=
  w005440 (T.w647272 _ _ (T.w647272 _ _ hX)) (T.w647272 _ _ hX) fun φ => by
    rw [T.w774946 ϑ φ _ (T.w647272 _ _ hX), w069507 w769879 _ hX, T.w056433, ← T.shift_add, w069507 _ _ hX]
    simp only [neg_add, sub_sub]
theorem w780090 (t : Matrix κ ι ℤ) (φ : ℝ) : (w247121 T φ ι).map t ≤ w247121 T φ κ := by
  have := T.w939556 (-φ) t ⟨_, T.w217317 ι⟩ ⟨_, T.w217317 κ⟩
  simp only [sup_eq_right.2 (w458927 t T.o)] at this
  rw [w271564, w271564]
  exact le_sup_left.trans this.ge
theorem w956639 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) :
    T.w857491 ϑ (X.map t) = (T.w857491 ϑ X).map t :=
  w005440 (T.w647272 _ _ (T.w944867 t X hX)) (T.w944867 t _ (T.w647272 _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.tov747052.Sub ι), (Z ⊔ w247121 T ψ ι).map t ⊔ w247121 T ψ κ = Z.map t ⊔ w247121 T ψ κ := fun ψ Z => by
      rw [Sub.v732127, sup_assoc, sup_eq_right.2 (w780090 t ψ)]
    have := T.w939556 (-ϑ) t ⟨_, T.w830435 (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.w217317 κ⟩)
    rw [← w069507 ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← w271564 T φ, e] at this
    rw [w069507 ϑ φ (T.w944867 t X hX), ← this]
    simp only [← w271564, e]

theorem w479343 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (w247121 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.w473026 hX.2.1 _).trans (w594099 T h).le)
theorem w427399 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.w857491 φ X) = T.rel X (w247121 T φ ι) := by rw [← hX.2.2 φ h, T.w961613]
theorem w327335 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) : T.w857491 φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem w345244 {l : ℝ → ℝ} (w081924 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using w081924 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, w081924 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := w081924 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := w081924 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra w713276
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 w713276))).1 hlt)
theorem w653006 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (w247121 T φ ι) = ENNReal.ofReal (φ * T.v857391 X) := by
  have := w345244 (l := fun a => (T.rel X (w247121 T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [v556251.v857391, ← this, ENNReal.ofReal_toReal (w479343 hX h)]
  · have hle : T.w857491 (a + b) X ≤ T.w857491 a X := by
      rw [← w157954 a b hX.1]
      exact (w512231 a (T.w647272 _ _ hX.1) hX.1).2 (w327335 hX hb)
    rw [← ENNReal.toReal_add (w479343 hX ha) (w479343 hX hb), ← w427399 hX ha,
      ← w427399 hX hb, ← w427399 hX (add_nonneg ha hb), T.rel_add hle (w327335 hX ha),
      ← w157954 a b hX.1, w530617 a hX.1 (T.w647272 _ _ hX.1)]
theorem w407204 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.w857491 φ X) = ENNReal.ofReal (φ * T.v857391 X) := by rw [w427399 hX h, w653006 hX h]
theorem w465640 {X Y : T.tov747052.Sub ι} (hX : T.v229830 X) (hY : T.v229830 Y) (h : X ≤ Y) (hr : T.v857391 X = T.v857391 Y) :
    X = Y := by
  refine le_antisymm h (w733473 hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : w247121 T φ ι ≤ X ⊔ w247121 T φ ι) (sup_le_sup_right h (w247121 T φ ι))
  rw [T.w899563, T.w899563, w653006 hX hφ, w653006 hY hφ, hr] at e
  have e' : T.rel (Y ⊔ w247121 T φ ι) (X ⊔ w247121 T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.w473026 le_sup_left _).trans e'.le)
theorem w762388 : T.v229830 (⊥ : T.tov747052.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, w831405]⟩
theorem w725224 : T.v857391 (⊥ : T.tov747052.Sub ι) = 0 := by rw [v556251.v857391, T.w644840 bot_le, ENNReal.toReal_zero]
theorem w891229 : T.v229830 (T.o.pow ι) :=
  ⟨w909028 T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := w523943 T (ι := ι) h
    rwa [w271564 T 0, neg_zero, w535229] at this⟩
theorem w846521 : T.v857391 (T.o.pow ι) = Fintype.card ι := by
  rw [v556251.v857391, w594099 T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem w194706 (t : Matrix κ ι ℤ) {X : T.tov747052.Sub ι} (hX : T.v229830 X) (hK : T.v229830 (X ⊓ v663963 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.w857491 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.v857391 (X ⊓ v663963 t ⊥)) =
      ENNReal.ofReal (ϑ * T.v857391 X) := by
  rw [w956639 ϑ t hX.1, ← w407204 hX h, T.w865360 t (w327335 hX h),
    ← w653006 hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.v518576 (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end w357961.w257410
