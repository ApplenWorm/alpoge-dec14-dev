module
public import P.M38715
import P.M68443
import P.M35296

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v517067
set_option warn.classDefReducibility false
universe u

namespace v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem w825317 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.w282760 S) :=
  v517067.w825317 hS ho
private theorem w445682 (S : T.Sub ι) : 0 ≤ T.v857391 S := ENNReal.toReal_nonneg
private theorem v229830.w868282 (h : T.v229830 S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.w857491 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.v857391 S) := by
  rw [w158477 h hφ, w407204 h hφ]

private theorem w117690 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.w282760 S φ = φ * r) : T.v229830 S := by
  have hr : w687699 T S = r := tendsto_nhds_unique (w734489 hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.w181628 t ht S hS) ((w369498 t hS w909028).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.w181628 t ht S hS) ((w369498 t hS w909028).2 ho)) inf_le_left
  rw [T.w961613, w652587 hS ho ht, hr, ← w212837 ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem w482162 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.v229830 S ↔ ∀ φ, 0 ≤ φ → T.w282760 S φ = φ * T.v857391 S :=
  ⟨fun h φ hφ => by rw [w282760, h.w868282 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (w445682 S))],
    w117690 hS ho⟩
theorem w891229 : T.v229830 (T.o.pow ι) ∧ T.v857391 (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨w909028, le_rfl, fun t ht => inf_eq_right.2 (T.w181628 t ht _ w909028)⟩, ?_⟩
  rw [v857391, w695196 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem w762388 : T.v229830 (⊥ : T.Sub ι) ∧ T.v857391 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, w831405]⟩, by rw [v857391, T.w644840 bot_le, ENNReal.toReal_zero]⟩
theorem v229830.v467638 (h : T.v229830 S) (h' : T.v229830 S') : T.v229830 (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, w328765 t h.1 h'.1]⟩
theorem v229830.w088030 (h : T.v229830 S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.v229830 B) :
    T.v229830 (S ⊓ B.v663963 g) := by
  refine ⟨T.w088030 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.w857491 t (T.o.pow ι) ≤ (T.w857491 t (T.o.pow κ)).v663963 g := v747052.Sub.v750146.1 <| by
    rw [← w956639 t g w909028]
    exact (w369498 t (T.w944867 g _ w909028) w909028).2 (w112036 g le_rfl)
  rw [w333525 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, v747052.Sub.v584414]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem v229830.w530411 (h : T.v229830 S) {B : T.Sub κ} (hB : T.v229830 B) :
    T.v229830 (S.w530411 B) ∧ T.v857391 (S.w530411 B) = T.v857391 S + T.v857391 B := by
  refine ⟨⟨T.w576429 S h.1 B hB.1, by rw [v747052.Sub.w016701]; exact v747052.Sub.w175913 h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [v747052.Sub.w016701, w309448 t w909028 w909028, v747052.Sub.w353628, h.2.2 t ht, hB.2.2 t ht, w309448 t h.1 hB.1]
  · rw [v857391, v747052.Sub.w016701, w309448 1 w909028 w909028, T.w004905, ENNReal.toReal_add
      (w440189 h.2.1 zero_le_one) (w440189 hB.2.1 zero_le_one), v857391, v857391]
theorem v229830.v561332 (h : T.v229830 S) (h' : T.v229830 S') (le : S ≤ S') (e : T.v857391 S' ≤ T.v857391 S) : S = S' := by
  refine le_antisymm le (w733473 h'.1 h.1 fun φ => T.strict ?_)
  have := w231834 le φ
  rw [h'.w868282 φ.cast_nonneg, h.w868282 φ.cast_nonneg] at this
  have key : T.rel S' (T.w247121 φ S) + ENNReal.ofReal (φ * T.v857391 S) ≤ 0 + ENNReal.ofReal (φ * T.v857391 S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem v229830.w530617 (h : T.v229830 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.w857491 t S) = ENNReal.ofReal (t * T.v857391 S) := w407204 h ht
private theorem v229830.w838414 (h : T.v229830 S) (h' : T.v229830 S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.w247121 φ S') = ENNReal.ofReal (φ * (T.v857391 S - T.v857391 S')) := by
  have := w231834 le φ
  rw [h.w868282 hφ, h'.w868282 hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (w445682 _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem v229830.w980270 (h : T.v229830 S) (h' : T.v229830 S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.w247121 φ S') ≤ ENNReal.ofReal (φ * (T.v857391 S - T.v857391 (S ⊓ S'))) :=
  (T.w895721 S (sup_le_sup_right inf_le_right _)).trans_eq (h.w838414 (h.v467638 h') inf_le_left hφ)

private theorem w569006 (hS : S ∈ T.C ι) :
    T.w171192 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.w857491 (-t) S) (T.v609327 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.v609327 S) (T.w247121 φ (T.o.pow ι ⊓ T.w857491 (-t) S))) atTop (𝓝 0) :=
  w999017 (fun _ => (T.C ι).inf_mem w909028 (T.w647272 _ S hS))
    (fun _ _ st => inf_le_inf_left _ (w884251 (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) w909028
    fun _ => inf_le_left
private theorem w064347 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.v609327 S) (T.w857491 φ (T.o.pow ι)) = T.rel S (T.w857491 φ S) := by
  have lim := ((w569006 hS).2 φ).add ((w845803 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.v609327 S) (T.w857491 φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.w857491 φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, w250947 hS]
      exact (w231834 ((w569006 hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem w434944 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.v857391 (T.v609327 S) = w687699 T S := by
  rw [v857391, w064347 hS ho zero_le_one, w687699]
theorem w253585 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.v229830 (T.v609327 S) ∧ S ≤ T.v609327 S ∧
    Tendsto (fun φ => T.w282760 S φ / φ) atTop (𝓝 (T.v857391 (T.v609327 S))) := by
  have sp := (w569006 hS).1
  have le : S ≤ T.v609327 S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, w033000 hS]))
  refine ⟨w117690 sp.1 (sp.2.2 _ w909028 fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := w687699 T S) fun φ hφ => ?_, le, ?_⟩
  · rw [w282760, w064347 hS ho hφ, w652587 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (w043521 S))]
  · rw [w434944 hS ho]
    exact w734489 hS ho
theorem w309285 (hS : S ∈ T.C ι) (h' : T.v229830 S') (le : S ≤ S') : T.v609327 S ≤ S' := by
  refine (w569006 hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem w909028 (T.w647272 (-t) S' h'.1)
  refine (inf_le_inf_left _ ((w369498 _ hS h'.1).2 le)).trans ((w369498 t hX h'.1).1 ?_)
  rw [w328765 t w909028 (T.w647272 _ S' h'.1), ← w571527 _ _ h'.1, add_neg_cancel, w033000 h'.1, inf_comm,
    h'.2.2 t t.2]
theorem w759215 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.v609327 (S ⊓ S') = T.v609327 S ⊓ T.v609327 S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (w253585 hS ho).1.v467638 (w253585 hS' ho').1
  have hs : T.v609327 S ⊔ T.v609327 S' ∈ T.C ι := (T.C ι).sup_mem (w253585 hS ho).1.1 (w253585 hS' ho').1.1
  have w603763 := w253585 hi (inf_le_left.trans ho)
  refine w603763.1.v561332 p ?_ ?_
  · exact le_inf (w309285 hi (w253585 hS ho).1 (inf_le_left.trans (w253585 hS ho).2.1))
      (w309285 hi (w253585 hS' ho').1 (inf_le_right.trans (w253585 hS' ho').2.1))
  · have := w550051 (w253585 hS ho).1.1 (w253585 hS ho).1.2.1 (w253585 hS' ho').1.1 (w253585 hS' ho').1.2.1
    have m := w423101 ((T.C ι).sup_mem hS hS') hs (sup_le (w253585 hS ho).1.2.1 (w253585 hS' ho').1.2.1)
      (sup_le_sup (w253585 hS ho).2.1 (w253585 hS' ho').2.1)
    have := w550051 hS ho hS' ho'
    rw [← w070850 (w253585 hS ho).1, ← w070850 (w253585 hS' ho').1, w434944 hS ho, w434944 hS' ho'] at *
    rw [w070850 p, w434944 hi (inf_le_left.trans ho)]
    linarith
theorem w226692 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.v609327 ((T.v609327 S).map g) = T.v609327 (S.map g) := by
  have p := w253585 hS ho
  have hm := T.w944867 g _ p.1.1
  have hm' := w253585 hm (w112036 g p.1.2.1)
  have hn := w253585 (T.w944867 g S hS) (w112036 g ho)
  refine (hn.1.v561332 hm'.1 (w309285 (T.w944867 g S hS) hm'.1 ((v747052.Sub.v146988 g p.2.1).trans hm'.2.1)) ?_).symm
  have k := w320717 g hS
  have k' := w320717 g p.1.1
  have a := w745846 g hS ho
  have b := w745846 g p.1.1 p.1.2.1
  have := w423101 k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [w434944 hm (w112036 g p.1.2.1), w434944 (T.w944867 g S hS) (w112036 g ho)]
  rw [← w070850 p.1, w434944 hS ho] at b
  linarith
theorem w539922 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.v857391 (T.v609327 S) = T.v857391 (T.v609327 (S.map g)) + T.v857391 (T.v609327 (S ⊓ v747052.Sub.v663963 g ⊥)) := by
  rw [w434944 hS ho, w434944 (T.w944867 g S hS) (w112036 g ho), w434944 (w320717 g hS) (inf_le_left.trans ho),
    w745846 g hS ho]
theorem w679105 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.v857391 (T.v609327 (S ⊔ S')) + T.v857391 (T.v609327 (S ⊓ S')) = T.v857391 (T.v609327 S) + T.v857391 (T.v609327 S') := by
  rw [w434944 ((T.C ι).sup_mem hS hS') (sup_le ho ho'), w434944 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    w434944 hS ho, w434944 hS' ho', w550051 hS ho hS' ho']

theorem w817543 {A : ℝ → T.Sub ι} (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) n ∧
      T.tow738040.w907786 n = ∫ b, (T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  v517067.w817543 hA anti int
set_option linter.unusedVariables false in
theorem w933511 {A : ℝ → T.Sub ι} (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.w857491 (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := v482028 (G := Set.range fun b => T.w857491 (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.w647272 _ _ (hA c).1) ⟨b, congrArg (fun X => T.w857491 (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.w455080 ι hN) lub.1)) ▸ lub
end v556251

end w357961
