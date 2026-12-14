module

public import P.M37829
public import P.M54542

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w859841
universe u
open w903466 w560912

section One
variable {L : Type*} [w694147 L]

theorem w785113 (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem w209520 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem w097846 (x y : w560912 L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (w663959 x y) := by
  exact ((w317781 x y).integrable_sq.add (w039952 x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using w785113 p)

theorem w946313 (x y : w560912 L) (A : ℝ≥0) :
    ∫ p, w336717 A p ∂w663959 x y ≤ dist x (x.v311397 A) ^ 2 + dist y (y.v311397 A) ^ 2 := by
  have key (p : ℝ × ℝ) : w336717 (A : ℝ) p ≤ w336717 (A : ℝ) p.1 + w336717 (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [w336717, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => w336717 (A : ℝ) p.1) (w663959 x y) :=
    ((w687610 x y).symm ▸ w935884 (w519821 x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have w066881 : Integrable (fun p : ℝ × ℝ => w336717 (A : ℝ) p.2) (w663959 x y) :=
    ((w362420 x y).symm ▸ w935884 (w519821 y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [w891747, w891747, ← w687610 x y, ← w362420 x y,
    integral_map measurable_fst.aemeasurable (w645517 _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (w645517 _).aestronglyMeasurable,
    ← integral_add m1 w066881]
  exact integral_mono (w935884 (w097846 x y) _) (m1.add w066881) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  (U : w694147.v821677 𝒰 L N) {x y : ∀ i, w560912 (L i)}

theorem w307669.w551955 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, w336717 A p ∂w663959 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.v908891 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (w946313 _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def w044106 (x : ∀ i, w560912 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def w106380 (x : ∀ i, w560912 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, w044106 U x b

theorem w367013 (x : ∀ i, w560912 (L i)) : Antitone (w044106 U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem w687750 (x : ∀ i, w560912 (L i)) : Antitone (w106380 U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem w334596 (x : ∀ i, w560912 (L i)) {a b : ℝ} (h : b < a) :
    w106380 U x a ≤ w044106 U x b :=
  biInf_le _ h

theorem w840165 (x y : ∀ i, w560912 (L i)) (a b : ℝ) :
    Tendsto (fun i => (w663959 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (w044106 U x a ⊓ w044106 U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = w044106 U x a ⊓ w044106 U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [w076839, e] using U.w466224 fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, w694147 (L i)] in
private theorem w803280 (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem w936032 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : w714832 (fun i => w663959 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (w106380 U x a ⊓ w106380 U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have w420189 : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (w044106 U x c ⊓ w044106 U y d) :=
    fun c d hc hd => (h.w468578 (closed a b) (w420189 c d) (sub hc hd)).2 _ _
      (w840165 U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (w106380 U x a ⊓ w106380 U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (w472769 (inf_le_inf (w334596 U x h2) (w334596 U y h4))).trans
      (((h.w468578 (closed _ _) (w420189 c d) (sub h1 h3)).1 _
        (w840165 U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      w044106 U x (a - 1 / ((n : ℝ) + 1)) ⊓ w044106 U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (w367013 U x (by gcongr)) (w367013 U y (by gcongr))
  have e : (⨅ n : ℕ, w044106 U x (a - 1 / ((n : ℝ) + 1)) ⊓ w044106 U y (b - 1 / ((n : ℝ) + 1))) =
      w106380 U x a ⊓ w106380 U y b := by
    simp only [w106380, w235693 (w367013 U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ w694147.w630051 anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (w803280 a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem w107669 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    w714832 (fun i => w663959 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := w307669.w551955 hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂w663959 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i w690237 w908940
    refine (w604758 (w097846 _ _) A).trans ?_
    rw [w650176]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := w280389 𝒰 (fun i => w663959 (x i) (y i))
    (fun i => w097846 _ _) (hC.mono fun i h => (w650176 _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.w234376 (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => w097846 _ _) hM).1⟩

theorem w040958 (hx : w307669 𝒰 x) : w023178 (w106380 U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := w107669 U hx hx
  have w749115 : γ.real univ = v296260 N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.w702817.congr fun _ => (w650176 _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine w214935 (μ := γ.map fun p => min p.1 p.2) (w687750 U x)
    (fun a => w690707 (w044106 U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (w106380 U x a),
      ← w936032 U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, w749115]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure w317132 (x : ∀ i, w560912 (L i)) (z : w560912 N) : Prop where
  w615437 : w307669 𝒰 x
  step : ∀ a, z.step a = w106380 U x a

theorem w415851 (hx : w307669 𝒰 x) : ∃ z, w317132 U x z :=
  ⟨w560912.v376620 (w106380 U x) (w040958 U hx), hx, fun _ => rfl⟩

variable {U} {z w : w560912 N}

theorem w317132.v633342 (h : w317132 U x z) (h' : w317132 U x w) : z = w :=
  w560912.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem w317132.w064986 (hx : w317132 U x z) (hy : w317132 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂w663959 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂w663959 z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := w107669 U hx.w615437 hy.w615437
  have e : w663959 z w = γ := w562734 z w fun a b => by
    rw [w936032 U hw, hx.step, hy.step]
  have w819175 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (w209520 p) w819175]
  rw [e]
  exact hw.w977183 (fun _ => w097846 _ _) hint
    (fun ε hε => w307669.w551955 hx.w615437 hy.w615437 ε hε) hf hK

end w357961.w859841
