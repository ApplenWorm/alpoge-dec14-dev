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
theorem w559724 (ϑ φ : ℝ) : T.w857491 ϑ (w247121 T φ ι) = w247121 T (ϑ + φ) ι := (v556251.w571527 ϑ φ (w909028 T)).symm
theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') : w247121 T φ' ι ≤ w247121 T φ ι := v556251.w884251 h (w909028 T)
theorem w594099 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (w247121 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := w909028 T (ι := ι)
  rw [← v556251.w530617 (-φ) ho (T.w647272 φ _ ho), ← v556251.w571527 _ _ ho, neg_add_cancel,
    v556251.w033000 ho, T.w056433 (-φ) ⟨_, T.w217317 ι⟩, neg_neg]
  exact (T.w415033 φ ι h).2

variable {T}
private theorem w960926 (X Y W : T.tov747052.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.w899563 (X ⊔ W), ← T.w899563 X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem w565875 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ w247121 T φ ι) (Y ⊔ w247121 T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ w247121 T φ ι) (Y ⊔ w247121 T φ ι) := fun a b hab => by
    simp only [w960926]
    exact T.w895721 X (sup_le_sup_left (w523943 T hab) Y)
  exact tendsto_nhds_unique (v556251.w886828 hX hY) (tendsto_atTop_iSup mono)
theorem w733473 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ w247121 T φ ι) : X ≤ Y :=
  v556251.w733473 hX hY fun n => h n n.cast_nonneg
theorem w005440 {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ w247121 T φ ι = Y ⊔ w247121 T φ ι) : X = Y :=
  le_antisymm (w733473 hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (w733473 hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem w069507 (ϑ φ : ℝ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) :
    T.w857491 ϑ X ⊔ w247121 T φ ι = (T.shift (-ϑ) ι ⟨_, T.w830435 (φ - ϑ) X hX⟩).1 :=
  (T.w774946 ϑ φ X hX).trans (T.w056433 ϑ ⟨_, T.w830435 (φ - ϑ) X hX⟩)
theorem w530617 (ϑ : ℝ) {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.w857491 ϑ X) (T.w857491 ϑ Y) = T.rel X Y := v556251.w530617 ϑ hX hY
theorem w512231 (ϑ : ℝ) {X Y : T.tov747052.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.w857491 ϑ X ≤ T.w857491 ϑ Y ↔ X ≤ Y := v556251.w369498 ϑ hX hY
theorem w831405 (ϑ : ℝ) : T.w857491 ϑ (⊥ : T.tov747052.Sub ι) = ⊥ := v556251.w831405 ϑ
theorem w157954 (ϑ w769879 : ℝ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) : T.w857491 ϑ (T.w857491 w769879 X) = T.w857491 (ϑ + w769879) X :=
  (v556251.w571527 ϑ w769879 hX).symm
theorem w780090 (t : Matrix κ ι ℤ) (φ : ℝ) : (w247121 T φ ι).map t ≤ w247121 T φ κ := by
  rw [← v556251.w956639 φ t (w909028 T)]
  exact (v556251.w369498 φ (T.w944867 t _ (w909028 T)) (w909028 T)).2 (w458927 t _)
theorem w956639 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.tov747052.Sub ι} (hX : X ∈ T.C ι) :
    T.w857491 ϑ (X.map t) = (T.w857491 ϑ X).map t := v556251.w956639 ϑ t hX

theorem w479343 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (w247121 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.w473026 hX.2.1 _).trans_eq (w594099 T h))
theorem w427399 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.w857491 φ X) = T.rel X (w247121 T φ ι) := by
  rw [← hX.2.2 φ h, T.w961613]
theorem w327335 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) : T.w857491 φ X ≤ X :=
  T.w181628 φ h X hX.1
theorem w345244 {l : ℝ → ℝ} (w081924 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := w081924 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := w081924 x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, w081924 _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra w713276
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 w713276)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have w143865 : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n w143865]
theorem w653006 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (w247121 T φ ι) = ENNReal.ofReal (φ * T.v857391 X) :=
  (w427399 hX h).symm.trans (hX.w530617 h)
theorem w407204 {X : T.tov747052.Sub ι} (hX : T.v229830 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.w857491 φ X) = ENNReal.ofReal (φ * T.v857391 X) := hX.w530617 h
theorem w465640 {X Y : T.tov747052.Sub ι} (hX : T.v229830 X) (hY : T.v229830 Y) (h : X ≤ Y) (hr : T.v857391 X = T.v857391 Y) :
    X = Y := hX.v561332 hY h hr.ge
theorem w762388 : T.v229830 (⊥ : T.tov747052.Sub ι) := v556251.w762388.1
theorem w725224 : T.v857391 (⊥ : T.tov747052.Sub ι) = 0 := v556251.w762388.2
theorem w891229 : T.v229830 (T.o.pow ι) := v556251.w891229.1
theorem w846521 : T.v857391 (T.o.pow ι) = Fintype.card ι := v556251.w891229.2
theorem w194706 (t : Matrix κ ι ℤ) {X : T.tov747052.Sub ι} (hX : T.v229830 X) (hK : T.v229830 (X ⊓ v663963 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.w857491 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.v857391 (X ⊓ v663963 t ⊥)) =
      ENNReal.ofReal (ϑ * T.v857391 X) := by
  have e := T.w865360 t (T.w181628 ϑ h X hX.1)
  have k : T.rel (X ⊓ v663963 t ⊥) (T.w857491 ϑ X) = T.rel (X ⊓ v663963 t ⊥) (T.w857491 ϑ (X ⊓ v663963 t ⊥)) := by
    refine T.v518576 ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [v556251.w956639 ϑ t hX.1, ← hX.w530617 h, ← hK.w530617 h, ← k, e]

end w357961.w257410
