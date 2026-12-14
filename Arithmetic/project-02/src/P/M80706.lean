import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def w919816 (U : w166840 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.v179057 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma w501640 (U : w166840 X (n + 1)) (φ : X → ℝ) : U.w907786 φ = ⨅ ε : Ioi (0 : ℝ), w919816 U φ ε := rfl

omit [TopologicalSpace X] in
private lemma w944152 {m : ℕ} (U : w166840 X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma w437976 {m : ℕ} (U : w166840 X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.v179057 φ ⊆ U.v179057 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma w666088 (l : v602443) {m : ℕ} (U : w166840 X m) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) (c : ℝ) : U.w021741 (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.w998366 m X U hU).2.2.2.2.2.2.1))

private lemma w377044 (l : v602443) {m : ℕ} (U : w166840 X m) (hU : U.w169128) {φ ψ : X → ℝ} (hψ : U.w021741 ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.v179057 φ) ≤ dim (U.v179057 ψ) := by
  have := ((l.w329465 m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (w437976 U h))

private lemma w889903 (U : w166840 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ w919816 U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.v179057 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma w459501 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) {φ ψ : X → ℝ} (hψ : U.w021741 ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.v179057 (s • (φ + ε • U.α))) ≤ dim (U.v179057 (s • (ψ + ε' • U.α)))) :
    w919816 U φ ε ≤ w919816 U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.w329465 _ X U hU).2 _ (w666088 l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma w255391 (U : w166840 X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => w919816 U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact w889903 U φ ε⟩

private lemma w755472 (U : w166840 X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.w907786 φ ≤ w919816 U φ ε :=
  ciInf_le (w255391 U φ) ⟨ε, hε⟩

private lemma w439474 (U : w166840 X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ w919816 U φ ε) :
    a ≤ U.w907786 φ :=
  le_ciInf fun ε => h ε ε.2

private lemma w943237 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) {ψ : X → ℝ}
    (hψ : U.w021741 ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.v179057 (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.v179057 (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.w329465 _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma w480901 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : w919816 U (c • φ) ε = c ^ (n + 1) * w919816 U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.v179057 (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := w943237 l U hU (w666088 l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have w133564 : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : w919816 U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) w133564 (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 w133564.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg w133564.le hs.1))]
  unfold w919816
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have w990265 : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, w990265]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma w713460 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ) {c : ℝ}
    (hc : 0 < c) : U.w907786 (c • φ) = c ^ (n + 1) * U.w907786 φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [w501640, w501640, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * w919816 U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [w480901 l U hU hφ hc ε]
  rfl

private lemma w774838 (U : w166840 X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.w907786 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.w907786 φ)) := by
  have hshift : ∀ ε δ : ℝ, w919816 U (φ + ε • U.α) δ = w919816 U φ (ε + δ) := fun ε δ => by
    simp only [w919816, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.w907786 φ ≤ U.w907786 (φ + ε • U.α) := fun ε hε =>
    w439474 U _ fun δ hδ => (w755472 U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [w501640] at hb
  obtain ⟨⟨η, hη⟩, w370142⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.w907786 (φ + ε • U.α) ≤ w919816 U (φ + ε • U.α) (η - ε) := w755472 U _ (sub_pos.2 hε.2)
    _ = w919816 U φ η := by rw [hshift, add_sub_cancel]
    _ < b := w370142

private lemma w557297 {m : ℕ} (U : w166840 X m) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma w842524 (l : v602443) (w228978 : w703683) (w421679 : w048809) (U : w166840 X (n + 1))
    (hU : U.w712291) {φ β : X → ℝ} (hφ : U.w021741 φ) (hβ : U.w021741 β) (w326949 : U.w618655 β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (w456639 : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.v179057 (s • (φ + ε • U.α))) ≤ dim (U.v179057 (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, w713276⟩ := w326949
  have hS := hU.1
  have w982945 : U.w021741 ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := w228978 (n + 1) X U ((k : ℝ) • β) hS w982945
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have w211589 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 w456639)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.w021741 ψ := Submodule.smul_mem _ _ (w666088 l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) w306636.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (w421679 (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (w557297 U) hψ w982945 hh w713276).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.w021741 b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ w306636] at hj1
    rw [div_lt_iff₀ w306636] at hj2
    constructor
    · rw [le_div_iff₀ w306636]; nlinarith
    · rw [div_le_iff₀ w306636]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have w123776 : U.w021741 (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (w666088 l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (w377044 l U hS w123776 fun x => ?_))
  have hα := w944152 U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma w508373 (l : v602443) (w228978 : w703683) (w421679 : w048809) (U : w166840 X (n + 1))
    (hU : U.w712291) {φ β : X → ℝ} (hφ : U.w021741 φ) (hβ : U.w021741 β) (w326949 : U.w618655 β) {t : ℝ} (ht : 0 ≤ t) :
    U.w907786 φ ≤ U.w907786 (φ + t • β) := by
  refine w439474 U _ fun η hη => (w755472 U φ (half_pos hη)).trans ?_
  exact w459501 l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (w842524 l w228978 w421679 U hU hφ hβ w326949 ht (half_lt_self hη))

private lemma w456414 {m : ℕ} (U : w166840 X m) {f : X → ℂ} (hf : U.w750543 f) : U.w750543 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma w188321 {m : ℕ} (U : w166840 X m) (hU : U.w712291) {B : X → ℝ} (hB : U.w026923 B) : U.w618655 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [v728589, w142498, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨w456414 U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma w394246 {m : ℕ} (U : w166840 X m) (hU : U.w712291) {φ : X → ℝ} (h : U.Le 0 φ) : U.w618655 φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨w456414 U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma w346860 {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma w382875 (w668541 : w474839) (U : w166840 X (n + 1)) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) (w573381 : 0 < U.w907786 φ) {ε : ℝ} (hε : 0 < ε) : U.w618655 (φ + ε • U.α) := by
  obtain ⟨k, hk, w578897⟩ := (((w668541 n X U φ (U.w907786 φ / 2) hU hφ).2 (half_lt_self w573381) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, w029106⟩ := w346860 fun h0 => by
    rw [h0] at hk
    have : 0 < U.w907786 φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos w573381) (pow_pos (by exact_mod_cast w578897) _)
    simp at hk
    linarith
  exact ⟨k, w578897, f, hf, w029106⟩

private lemma w929504 (l : v602443) (w228978 : w703683) {m : ℕ} (U : w166840 X m) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) {c : ℝ} (hc : 0 < c) (he : U.w618655 φ) {ε : ℝ} (hε : 0 < ε) : U.w618655 (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨w938110, hz, C, hC⟩, h0⟩ := he
  have hα : U.w021741 U.α := Submodule.subset_span (l.w998366 m X U hU).2.2.2.2.2.2.1
  have hχ : U.w021741 ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := w228978 m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
  have w901741 : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.w021741 ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have w032352 : U.w021741 (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have w107972 : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.v832321 (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (w938110 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [w107972, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := w944152 U y
        nlinarith
  have hfin := ((l.w329465 m X U hU).2 _ w032352).2.1
  have hpos : 0 < dim (U.v832321 (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, w029106⟩ := w346860
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.v832321 (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, w029106⟩
  simpa [ψ] using hf

private lemma w674260 (l : v602443) {m : ℕ} (U : w166840 X m) (hU : U.w712291) {φ : X → ℝ} (hφ : U.w021741 φ) :
    ∃ c : ℕ, U.w618655 ((c : ℝ) • U.α - φ) := by
  have w245098 := l.w998366 m X U hU.1
  obtain ⟨a, C, hC⟩ := (w245098.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have w938110 : U.w750543 fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((w245098.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨w456414 U w938110, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem w419472 : w251328 := by
  intro l w228978 w421679 w668541 n X _ U φ hU hφ
  exact ⟨w439474 U φ fun ε hε => w889903 U φ ε, fun c hc => w713460 l U hU.1 hφ hc,
    w774838 U φ, fun β hβ w326949 t ht => w508373 l w228978 w421679 U hU hφ hβ w326949 ht,
    fun B hB => w188321 U hU hB, w394246 U hU, fun w573381 ε hε => w382875 w668541 U hU.1 hφ w573381 hε,
    fun c hc he ε hε => w929504 l w228978 U hU.1 hφ hc he hε, w674260 l U hU hφ⟩

end w439130.w705092.v262492
