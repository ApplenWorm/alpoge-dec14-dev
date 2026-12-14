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
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem w209520 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem w097846 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (w663959 x y) :=
  ((w317781 x y).integrable_sq.add (w039952 x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (w785113 p))

theorem w946313 (x y : w560912 L) (A : ℝ≥0) :
    ∫ p, w336717 A p ∂w663959 x y ≤ dist x (x.v311397 A) ^ 2 + dist y (y.v311397 A) ^ 2 := by
  have cont := w645517 (E := ℝ) A
  have w212942 := w935884 (w519821 x) A
  have w827357 := w935884 (w519821 y) A
  rw [w891747, w891747]
  rw [← w687610 x y] at w212942 ⊢
  rw [← w362420 x y] at w827357 ⊢
  have w094679 := w212942.comp_measurable measurable_fst
  have w374832 := w827357.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (w935884 (w097846 x y) A) (w094679.add w374832) fun p => ?_).trans_eq
    (integral_add w094679 w374832)
  simp only [w336717, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  (U : w694147.v821677 𝒰 L N) {x y : ∀ i, w560912 (L i)}

theorem w307669.w551955 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, w336717 A p ∂w663959 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.v908891 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (w946313 _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def w044106 (x : ∀ i, w560912 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def w106380 (x : ∀ i, w560912 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, w044106 U x b

theorem w367013 (x : ∀ i, w560912 (L i)) : Antitone (w044106 U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem w687750 (x : ∀ i, w560912 (L i)) : Antitone (w106380 U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem w334596 (x : ∀ i, w560912 (L i)) {a b : ℝ} (h : b < a) : w106380 U x a ≤ w044106 U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem w840165 (x y : ∀ i, w560912 (L i)) (a b : ℝ) :
    Tendsto (fun i => (w663959 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (w044106 U x a ⊓ w044106 U y b))) := by
  simp only [w076839, w044106, ← map_inf U.cls]
  exact U.w466224 _

theorem w936032 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : w714832 (fun i => w663959 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (w106380 U x a ⊓ w106380 U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have w517091 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (w044106 U x a ⊓ w044106 U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (w044106 U x a' ⊓ w044106 U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.w468578 (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (w840165 U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (w840165 U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := w694147.w630051 (a := fun n : ℕ => w044106 U x (a - 1 / (n + 1)) ⊓ w044106 U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (w367013 U x (w517091 a hmn)) (w367013 U y (w517091 b hmn))
    rw [iInf_inf_eq, ← w235693 (w367013 U x), ← w235693 (w367013 U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (w517091 a hmn)) (Ici_subset_Ici.2 (w517091 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (w235693 (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (w919496.w472769 (inf_le_inf (w334596 U x h₂) (w334596 U y h₄))).trans (step h₁ h₃).1

include U in
theorem w107669 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    w714832 (fun i => w663959 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.w551955 hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂w663959 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := w604758 (w097846 (x i) (y i)) A
    rw [w650176] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := w280389 𝒰 (fun i => w663959 (x i) (y i)) (fun i => w097846 _ _)
    (hC.mono fun i hi => (w650176 _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.w234376 (by fun_prop) (fun p => sq_nonneg _)
    (fun i => w097846 _ _) hM).1⟩

theorem w040958 (hx : w307669 𝒰 x) : w023178 (w106380 U x) := by
  obtain ⟨γ, _, hγ, int⟩ := w107669 U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine w214935 (w687750 U x) (w690707 _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (w106380 U x a), ← w936032 U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, w650176, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.w702817
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (w287475 int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (w209520 p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure w317132 (x : ∀ i, w560912 (L i)) (z : w560912 N) : Prop where
  w615437 : w307669 𝒰 x
  step : ∀ a, z.step a = w106380 U x a

theorem w415851 (hx : w307669 𝒰 x) : ∃ z, w317132 U x z := ⟨.v376620 _ (w040958 U hx), hx, fun _ => rfl⟩

variable {U} {z w : w560912 N}

theorem w317132.v633342 (h : w317132 U x z) (h' : w317132 U x w) : z = w :=
  w560912.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem w317132.w064986 (hx : w317132 U x z) (hy : w317132 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂w663959 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂w663959 z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := w107669 U hx.w615437 hy.w615437
  have w819175 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [w562734 z w fun a b => by rw [w936032 U hγ, hx.step, hy.step]]
  refine hγ.w977183 (fun i => w097846 _ _) int (hx.w615437.w551955 hy.w615437) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (w209520 p) w819175]

end w357961.w859841
