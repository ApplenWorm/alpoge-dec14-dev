module

public import P.M89446
import P.M32309

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (w733344 j κ) := by unfold w733344; infer_instance
theorem w261979 (s t : B → ℝ≥0) : Measurable (v957874 s t) := by
  unfold v957874
  fun_prop
theorem w110173 : Measurable (w340883 : v080436 B → B → ℝ) := by
  unfold w340883
  fun_prop
private theorem w558465 {q : B → v080436 B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem w839738 (β : B) : Measurable fun ω : v080436 B => w340883 ω β := (measurable_pi_apply β).comp w110173
namespace w478944
variable (P : w478944)
theorem w352401 : MeasurableSet (P.w178482 : Set (v080436 B)) :=
  w558465 fun β => (measurableSet_le measurable_const (w839738 β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : v080436 B => (ω β).2))
theorem w190127 : MeasurableSet (P.w179815 : Set (v080436 B)) := by
  refine P.w352401.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (w839738 β)
theorem w450023 : MeasurableSet (P.w207015 : Set (v080436 B)) :=
  w558465 fun β => (measurableSet_le measurable_const (w839738 β)).inter
    (measurableSet_lt (w839738 β) measurable_const)
theorem w041753 : MeasurableSet (P.w682062 : Set (v080436 B)) :=
  P.w450023.inter <| w558465 fun β =>
    have h : Measurable fun ω : v080436 B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem w880542 : Measurable (P.y : v080436 B → B → ℝ) := by
  unfold y
  fun_prop
theorem w912625 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.w040854 G) :=
  P.w450023.inter ((by fun_prop : Measurable fun (ω : v080436 B) β => (ω β).2) h)
theorem w809042 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.w533395 G) :=
  P.w450023.inter (P.w880542 h)

private theorem w263026 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w207015 ∩ {ω : v080436 B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have w046396 : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (w046396.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [w207015, w340883, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem w436523 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w040854 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.w263026 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem w970997 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w533395 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.w263026 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (w114978.v434556 j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (v080436 B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (w046396 : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(w733344 j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have w556767 : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top w556767
  have w688553 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := w114978.w100459 j hκ hS hfin fun ω hω => w114978.w670331 j hκ hε hε' hA hAN hN (w046396 ω hω)
  rw [w688553] at h
  simpa only [hr, mul_assoc] using h
end w478944

private theorem w722672 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem w143864 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem w868178 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (w114978.v434556 j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (w114978.v434556 j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [w114978.v434556, w114978.w792971 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

theorem w940095 (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : w478944, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.v364617 j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (w790592 B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      add_le_add_left (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, w740289⟩ := w722672 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have w430840 : 0 < ν := by positivity
  have w756632 : ν ≤ ε := div_le_self hε.le hA₁
  have w049801 : A * ν = ε := by rw [hν]; field_simp
  set c := (w114978.v434556 j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => w114978.w430386 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, w555882, htail⟩ := w143864 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ w645331 => ?_⟩
  have w424828 : 3 ≤ σ := (le_max_left _ _).trans w645331
  have hσ : 0 < σ := by linarith
  have w619423 : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans w645331)
  let P : w478944 :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (w114978.v434556 j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using w868178 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos w430840 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have w730101 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have w947021 := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← w049801]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, w421817 := hε', w339360 := rfl, w722946 := mul_pos hA hσ
        w641148 := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        w492416 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        w543108 := fun G hG hG' => w947021 hG' (P.w912625 hG) (P.w436523 hΔ.le hG) ?_
        w884229 := fun G hG hG' => w947021 hG' (P.w809042 hG) (P.w970997 hΔ.le hG) ?_
        tail := ?_
        w356112 := show 0 ≤ A * σ / (2 * n) by positivity
        w938749 := fun β => ?_
        small := ?_ }
    · rintro ω ⟨w573381, hx⟩ β
      have h₁ := w573381 β
      have h₂ := hG' _ hx β
      simp only [w340883, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨w573381, hx⟩ β
      have h₁ := w573381 β
      have h₂ := hG' _ hx β
      simp only [w340883, w478944.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (w114978.w725267 j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (w756632.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right w740289 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (w410910 hN) hr₀.le

end w357961.w560388.w779380
