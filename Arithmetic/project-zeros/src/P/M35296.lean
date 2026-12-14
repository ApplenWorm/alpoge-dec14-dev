module
public import P.M38715
public import P.M21322
public import P.M19577
import P.M82397

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.v517067
open v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem w388190 (φ : ℝ) : T.w857491 φ (T.o.pow ι) ∈ T.C ι := T.w647272 φ _ w909028

theorem w025931 (s t : ℝ) : T.w857491 s (T.w857491 t (T.o.pow ι)) = T.w857491 (s + t) (T.o.pow ι) :=
  (w571527 s t w909028).symm

theorem w695196 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.w857491 φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← w530617 (-φ) w909028 (w388190 φ), w025931, neg_add_cancel, w033000 w909028,
    show T.w857491 (-φ) (T.o.pow ι) = _ from T.w056433 (-φ) ⟨_, T.w217317 ι⟩, neg_neg]; exact (T.w415033 φ ι h).2

theorem w967006 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.w857491 φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.w473026 ho _).trans (w695196 h).le

theorem w440189 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.w857491 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w967006 ho h)

theorem w212837 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.w282760 S φ) = T.rel S (T.w857491 φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (w440189 ho h)

theorem w916921 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.w282760 S φ := ENNReal.toReal_nonneg

theorem w332222 (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.w282760 S φ ≤ T.w282760 S' φ :=
  ENNReal.toReal_mono (w440189 ho h) (T.w473026 le _)

private theorem w943354 (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.w961613 S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.w961613]; congr 1
  exact T.v518576 (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem w231834 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.w857491 φ (T.o.pow ι)) = T.rel S (T.w247121 φ B) + T.rel B (T.w857491 φ (T.o.pow ι)) := by
  rw [w943354 S (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ T.w247121 φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.w513545 inf_le_left]

def v133105 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.w857491 φ (T.o.pow ι)) (T.w857491 (φ + ϑ) (T.o.pow ι))

theorem w264334 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.w857491 (φ + ϑ) (T.o.pow ι)) = T.rel S (T.w857491 φ (T.o.pow ι)) + v133105 S φ ϑ :=
  w943354 S (w884251 (le_add_of_nonneg_right h) w909028)

theorem w758547 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : v133105 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold v133105; refine (T.w473026 inf_le_right _).trans (le_of_eq ?_)
  rw [← w025931, w530617 φ w909028 (w388190 ϑ), w695196 h]

theorem w722187 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : v133105 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w758547 S φ h)

theorem w926718 (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (w370961 : 0 ≤ ϑ) :
    T.w282760 S (φ + ϑ) - T.w282760 S φ = (v133105 S φ ϑ).toReal := by
  unfold v556251.w282760
  rw [w264334 S φ w370961, ENNReal.toReal_add (w440189 ho hφ) (w722187 S φ w370961), add_sub_cancel_left]

theorem w547683 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : v133105 S φ ϑ ≤ v133105 S (δ + φ) ϑ := by
  unfold v133105
  rw [← w530617 δ ((T.C ι).inf_mem hS (w388190 φ)) (w388190 _), w025931, w328765 δ hS (w388190 φ),
    w025931, ← add_assoc]; exact T.w473026 (inf_le_inf_right _ (T.w181628 δ hδ S hS)) _

theorem w250947 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    v133105 S φ ϑ = T.rel (T.o.pow ι ⊓ T.w857491 (-φ) S) (T.w857491 ϑ (T.o.pow ι)) := by
  unfold v133105
  rw [← w530617 (-φ) ((T.C ι).inf_mem hS (w388190 φ)) (w388190 _), w328765 (-φ) hS (w388190 φ),
    w025931, w025931, neg_add_cancel, neg_add_cancel_left, w033000 w909028, inf_comm]

private theorem w277791 (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.w282760 S y - T.w282760 S x ∧ T.w282760 S y - T.w282760 S x ≤ (y - x) * Fintype.card ι := by
  have e := w926718 ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (w758547 S x (sub_nonneg.2 hxy))⟩

theorem w469592 (ho : S ≤ T.o.pow ι) : ContinuousOn (T.w282760 S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := w277791 ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := w277791 ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem w825317 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.w282760 S) :=
  w658362 (w469592 ho) fun c h h₀ h₁ => by
  have e₁ := w926718 ho h₁ h₀
  have e₂ := w926718 ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := w547683 hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (w722187 S c h₀) m]

theorem w845803 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => v133105 S φ t) atTop (𝓝 (T.rel S (T.w857491 t S))) := by
  refine ((w886828 hS (T.w647272 t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := w231834 (T.w181628 t ht S hS) (φ + t)
  rw [w264334 S φ ht, add_comm φ t, ← w025931, w530617 t hS (w388190 φ)] at e
  show T.rel (T.w247121 (φ + t) S) (T.w247121 (φ + t) (T.w857491 t S)) = _
  rw [(ENNReal.add_right_inj (w440189 ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [v556251.w247121]; rw [sup_comm S, T.w513545 le_sup_right]

private theorem w444061 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    v133105 S φ t ≤ T.rel S (T.w857491 t S) :=
  ge_of_tendsto ((w845803 hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => w547683 hS φ t hδ)

theorem w746561 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.w857491 t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (w845803 hS ho ht) fun φ => w758547 S φ ht)

variable (T) in
def w687699 (S : T.Sub ι) : ℝ := (T.rel S (T.w857491 1 S)).toReal

theorem w043521 (S : T.Sub ι) : 0 ≤ w687699 T S := ENNReal.toReal_nonneg

theorem w652587 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.w857491 t S) = ENNReal.ofReal (t * w687699 T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.w857491 (a + b) S) = T.rel S (T.w857491 a S) + T.rel S (T.w857491 b S) :=
    fun a b ha hb => by
      rw [w571527 a b hS, T.rel_add ((w369498 a (T.w647272 b S hS) hS).2 (T.w181628 b hb S hS)) (T.w181628 a ha S hS),
        w530617 a hS (T.w647272 b S hS)]
  have := w172601 (l := fun a => (T.rel S (T.w857491 a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (w746561 hS ho ha) (w746561 hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (w746561 hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem w038797 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.w282760 S (φ + t) - T.w282760 S φ) atTop (𝓝 (t * w687699 T S)) := by
  have h := (ENNReal.tendsto_toReal (w746561 hS ho ht)).comp (w845803 hS ho ht)
  rw [w652587 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (w043521 S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (w926718 ho hφ ht).symm)

theorem w734489 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.w282760 S φ / φ) atTop (𝓝 (w687699 T S)) := by
  refine w157471 (w825317 hS ho) (w916921 S) (fun x hx => ?_)
    (by simpa only [one_mul] using w038797 hS ho zero_le_one)
  have z : T.w282760 S 0 = 0 := by rw [v556251.w282760, w033000 w909028, T.w644840 ho, ENNReal.toReal_zero]
  have e := w926718 ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (w043521 S)), ← w652587 hS ho hx]
  exact ENNReal.toReal_mono (w746561 hS ho hx) (w444061 hS ho hx 0)

theorem w423101 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : w687699 T S ≤ w687699 T S' :=
  le_of_tendsto_of_tendsto (w734489 hS (le.trans ho)) (w734489 hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (w332222 ho le hφ.le) hφ.le)

theorem w550051 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    w687699 T (S ⊔ S') + w687699 T (S ⊓ S') = w687699 T S + w687699 T S' := by
  have e := T.w680505 (T.w181628 1 zero_le_one S hS) (T.w181628 1 zero_le_one S' hS')
  rw [← w268126 1 hS hS', ← w328765 1 hS hS'] at e
  unfold w687699
  rw [← ENNReal.toReal_add (w746561 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (w746561 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (w746561 hS ho zero_le_one) (w746561 hS' ho' zero_le_one)]

theorem w112036 (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (v747052.Sub.v146988 g ho).trans (v747052.Sub.w458927 g _)

theorem w320717 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ v747052.Sub.v663963 g ⊥ ∈ T.C ι :=
  T.w088030 g S hS ⊥ (T.bot_mem' κ)

theorem w745846 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    w687699 T S = w687699 T (S.map g) + w687699 T (S ⊓ v747052.Sub.v663963 g ⊥) := by
  have k : T.rel (S ⊓ v747052.Sub.v663963 g ⊥) (T.w857491 1 S) = T.rel (S ⊓ v747052.Sub.v663963 g ⊥) (T.w857491 1 (S ⊓ v747052.Sub.v663963 g ⊥)) := by
    rw [w333525 1 g hS (T.bot_mem' κ), w831405]
    exact T.v518576 (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold w687699
  rw [T.w865360 g (T.w181628 1 zero_le_one S hS), ← w956639 1 g hS, k,
    ENNReal.toReal_add (w746561 (T.w944867 g S hS) (w112036 g ho) zero_le_one)
      (w746561 (w320717 g hS) (inf_le_left.trans ho) zero_le_one)]

theorem w158477 (h : T.v229830 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.w857491 t (T.o.pow ι)) = T.rel S (T.w857491 t S) := by rw [← T.w961613, h.2.2 t ht]

theorem w070850 (h : T.v229830 S) : T.v857391 S = w687699 T S := by unfold w687699 v556251.v857391; rw [w158477 h zero_le_one]

theorem w407204 (h : T.v229830 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.w857491 t S) = ENNReal.ofReal (t * T.v857391 S) := by rw [w652587 h.1 h.2.1 ht, w070850 h]

end w357961.v517067
