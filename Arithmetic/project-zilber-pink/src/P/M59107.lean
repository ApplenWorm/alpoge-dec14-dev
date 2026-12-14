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
  unfold v957874; fun_prop
theorem w110173 : Measurable (w340883 : v080436 B → B → ℝ) := by
  unfold w340883; fun_prop
namespace w478944
variable (P : w478944)
theorem w352401 : MeasurableSet (P.w178482 : Set (v080436 B)) := by
  unfold w178482 w340883; measurability
theorem w190127 : MeasurableSet (P.w179815 : Set (v080436 B)) := by
  unfold w179815 w340883
  exact P.w352401.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem w450023 : MeasurableSet (P.w207015 : Set (v080436 B)) := by
  unfold w207015 w340883; measurability
theorem w041753 : MeasurableSet (P.w682062 : Set (v080436 B)) := by
  unfold w682062 w207015 w340883; measurability
theorem w880542 : Measurable (P.y : v080436 B → B → ℝ) := by
  unfold y; fun_prop
theorem w912625 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.w040854 G) :=
  P.w450023.inter (h.preimage (f := fun ω : v080436 B => fun β => (ω β).2) (by fun_prop))
theorem w809042 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.w533395 G) :=
  P.w450023.inter (h.preimage P.w880542)

private theorem w263026 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w207015 ∩ {ω : v080436 B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem w436523 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w040854 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.w263026 hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem w970997 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.w533395 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.w263026 hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (w114978.v434556 j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (v080436 B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (w046396 : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(w733344 j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have w012822 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := w114978.w100459 j hκ hS hfin fun ω hω =>
    w114978.w670331 j hκ hε hε' hA hAN hN (w046396 ω hω)
  simpa only [w012822, hr, mul_assoc] using this
end w478944

private theorem w722672 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem w143864 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem w868178 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (w114978.v434556 j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (w114978.v434556 j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [w114978.v434556, w114978.w792971 _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem w940095 (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : w478944, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.v364617 j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (w790592 B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, w308555, w190548⟩ := w722672 (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have w316566 : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have w221587 : 0 < ν := by positivity
  have w756632 : ν ≤ ε := div_le_self hε.le hA1
  have w049801 : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < w114978.v434556 j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => w114978.w430386 _ hκ _
  set c := (w114978.v434556 j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, w555882, w770969⟩ := w143864 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have w961853 : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos w221587 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 w961853, fun σ hσ => ?_⟩
  have w643469 : 3 ≤ σ := le_of_max_le_left hσ
  have w285801 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have w732630 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := w732630.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (w114978.v434556 j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact w868178 j A (ε * ν) w732630
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, w239323, hPN, w399736, hPR, hPε, w895930, hPs⟩ : ∃ P : w478944, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have w595136 : 0 < P.N := by rw [hPN]; positivity
  have w647932 : 0 ≤ P.Δ := by rw [w399736]; positivity
  have w730101 : P.Δ ≤ P.N := by rw [w399736, hPN]; nlinarith [mul_pos w221587 w732630]
  have w671926 : 0 < P.A := by rw [w239323]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [w239323, hPN, hPε]; linear_combination σ ^ 2 * w049801
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have w227885 : P.r = (w114978.v434556 j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [w895930, w239323, w399736, hr]
  have w046396 : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.w040854 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.w533395 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [w340883, w478944.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, w239323, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [w399736, hPε, hPN], ?_, w671926,
    ?_, w895930 ▸ hr0, fun G hG w075897 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') w671926.le w647932 hAN hNN w227885 w075897
      (P.w912625 hG) (P.w436523 w647932 hG) (w046396 w075897).1,
    fun G hG w075897 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') w671926.le w647932 hAN hNN w227885 w075897
      (P.w809042 hG) (P.w970997 w647932 hG) (w046396 w075897).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, w399736]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right w555882 w732630.le
  · refine (w114978.w725267 j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, w895930, w399736]
    convert w770969 using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, w239323, w399736, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [w308555, w732630]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [w756632, w316566, w732630]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, w399736, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right w190548
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [w895930]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w410910 w595136) hr0.le)
    rw [hPN, ← hrs]; ring

end w357961.w560388.w779380
