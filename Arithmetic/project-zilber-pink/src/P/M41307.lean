module
public import P.M06398
public import P.M94669
public import P.M70872
public import P.M03058
public import P.M24022
public import P.M29175
public import P.M38376
public import P.M05351
public import P.M74114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w883580.w086738
open w357961 w357961.w080701 w903466

def v859438 (g : w566519) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def w310399 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.w274817 L / 2) (v859438 g L m (m * wd)) (v859438 g L m ((m : ℝ) ^ 2 * wd))

theorem w291181 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    w310399 g L m ℓ wd μ = 0 := by
  simp [w310399, w725566, not_lt.mpr hμ]

theorem w851299 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.v753664 ω S n a q B e) : w.v753664 ω S n a q' B e := by
  subst hq
  exact h

theorem w291244 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (hE : w369767 E)
    (e : Γ ≃ Δ) : w369767 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem w265815 {w : w178017} {ω : v052466} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (w105730 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.v753664 ω S n s (fun p => q (w105730.symm p)) B e) :
    w.v753664 ω S n (fun P x => s P (w105730 x)) q B e := by
  intro X hX
  have hX' : w369767 (fun o (p : Fin A × Fin A) => X (w105730.symm p) o) :=
    w291244 hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) w105730)
  have h2 := (h (fun p => X (w105730.symm p)) hX').v182645 hst w105730.symm
  have hV : ((fun p => w136914 (X (w105730.symm p))) ∘ w105730.symm.symm) = fun x => w136914 (X x) := by
    funext x
    have key : ∀ y, y = x → w136914 (X y) = w136914 (X x) := by rintro y rfl; rfl
    exact key _ (w105730.symm_apply_apply x)
  have ha : (fun P => s P ∘ w105730.symm.symm) = fun P x => s P (w105730 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem w790676 {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w264242 κ ω g L m h k Y ℓ S G wd) :
    0 ≤ v859438 g L m (m * wd) ∧ v859438 g L m (m * wd) ≤ v859438 g L m ((m : ℝ) ^ 2 * wd) ∧
      g.w274817 L / 2 * Real.exp (((v859438 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have w095346 : 0 < g.w274817 L := by
    unfold w566519.w274817 w566519.w400052
    exact mul_pos g.w751549 (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have w462571 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have w721472 : g.w274817 L ≤ wd := by
    have := hR.w622578
    nlinarith
  have w807260 : 0 < wd := lt_of_lt_of_le w095346 w721472
  have w869803 : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left w807260.le hm
  have w515705 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this w807260.le
  have hM2 : g.w274817 L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.w274817 L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold v859438
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold v859438
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right w515705 hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.w274817 L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.w274817 L / 2) := div_pos (by linarith) hj2
    have hfl : ((v859438 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold v859438
      exact Int.floor_le _
    have hρ : ((w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold w108474
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((v859438 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((v859438 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have w304552 : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans w304552 (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have w354342 : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.w274817 L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.w274817 L / 2 * Real.exp (((v859438 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.w274817 L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [w354342]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem w491441 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (w310399 g L m ℓ wd) :=
  w613055.w641152 _ _ _ _ _ _

theorem w183777 (A α : ℕ) (x : ℝ) : 0 ≤ v117186 A α x ∧ v117186 A α x ≤ 1 := by
  unfold v117186
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem w453870 (A α : ℕ) : v117186 A α 0 = 0 := by
  unfold v117186
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem w570489 (A α : ℕ) : Continuous (v117186 A α) := by
  unfold v117186
  fun_prop

theorem w680542 (g : w566519) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ w310399 g L m ℓ wd μ := by
  have he := w120115 (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold w310399 w725566
  split_ifs
  · exact w613055.w712328 he (by norm_num) _ _ _
  · exact le_rfl

theorem w032818 (g : w566519) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    w849085 1 (w710744 fun μ => (v117186 (2 ^ h) α (w310399 g L m ℓ wd μ)).toNNReal) := by
  refine w228168 ?_ ⟨1, fun μ => ?_⟩
  · exact ((w570489 _ _).measurable.comp (w491441 g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (w183777 _ _ _).1]
    exact (w183777 _ _ _).2

theorem w467830 (g : w566519) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((w710744 (fun μ => (v117186 (2 ^ h) α (w310399 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold w710744
  split_ifs
  · rw [Real.coe_toNNReal _ (w183777 _ _ _).1]
    exact (w183777 _ _ _).2
  · simp

theorem w338836 (g : w566519) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, w310399 g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := w120115 (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.w274817 L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold w566519.w274817 w566519.w400052; have := g.w751549; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = v859438 g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = v859438 g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold w310399 w725566 at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (w613055.w685754 he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have w860464 : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at w860464
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have w463900 : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [w463900, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem w490983 (g : w566519) (i₀ i₁ i : ℕ) : Measurable (g.w771401 i₀ i₁ i) := by
  unfold w566519.w771401
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold w566519.w158275; exact measurableSet_Ioc)
  · exact measurable_const

theorem w232109 (g : w566519) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.w771401 i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold w566519.w771401
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.w158275 j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem w734279 (g : w566519) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.w771401 i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold w566519.w771401 at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, w475282⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero w475282
    unfold w566519.w158275 at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.w751549
    have hη := g.w890138
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem w061947 (p : ℕ) [Fact p.Prime] (g : w566519) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.w521941 p 1 (w710744 fun μ => (v117186 (2 ^ h) α (w310399 g L m ℓ wd μ)).toNNReal) (g.w771401 i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (v117186 (2 ^ h) α (w310399 g L m ℓ wd μ) - g.w771401 i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := w338836 g L m wd hm hℓ
  have hβ := g.w751549
  have hst := w032818 g L m h ℓ wd α
  have key := w455941 p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => w490983 g i₀ i₁ i)
    (fun i μ => ⟨(w467830 g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (w232109 g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [w710744, ite_true, Real.coe_toNNReal _ (w183777 _ _ _).1]
  · intro i μ w713276
    rcases w713276 with w713276 | w713276
    · unfold w710744 at w713276
      split_ifs at w713276 with w802658
      · have hφ : w310399 g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply w713276
          show (v117186 (2 ^ h) α (w310399 g L m ℓ wd μ)).toNNReal = 0
          rw [h0, w453870]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl w713276
    · obtain ⟨_, h1, h2⟩ := w734279 g i₀ i₁ i μ w713276
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end w883580.w086738
