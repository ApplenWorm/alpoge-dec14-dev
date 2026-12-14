module

public import P.M09698
public import P.M50558
public import P.M48199
public import P.M62856
public import P.M52114
public import P.M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w000674

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w163627 {w : w883580.w178017} {u : w.A.M.F} {R : ℝ} (hu : w032032 u R) (t : ℝ≥0) :
    w032032 (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [w903466.v720974, NNReal.coe_zero, zero_mul]
    exact w565168.w624076
  · have w846707 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [w560912.w927538 ht, neg_div, mul_div_cancel_left₀ _ w846707.ne']
      exact h1
    · rw [w560912.w927538 ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ w846707, mul_comm]
      exact ha

private theorem w840941 {w : w883580.w178017} {sc : w816080} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : v527728 g) :
    v477383.w790130 (w889322.smul c (v477383.v663963 g hg (w889322.v361912 fun α => w889322.smul (wt α) (J α).tow223076.tow889322)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have w393345 : w369767 fun o => g (X o) := v477383.w723595 hg X hX
  have w111153 : ∀ α, w369767 fun o => g (X o) α := w883580.w644756 (X := fun α o => g (X o) α) w393345
  choose u hu hd using fun α => (J α).tow223076.approx _ (w111153 α)
  refine ⟨c • w381257 Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have w046396 : w032032 (w381257 Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      w134641 (r := fun x a => w032032 x a) w565168.w624076
        (fun x a y b hx hy => hx.box hy) (fun α _ => w163627 (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have w221876 : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (w163627 w046396 c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • w381257 Finset.univ (fun α => wt α • u α))
      (c • w381257 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [w903466.w889043]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (w381257 Finset.univ (fun α => wt α • u α)) (w381257 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := w121177 _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [w903466.w889043]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem w999336 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a) (v : v617641),
      v477383.w790130 (w889322.smul (w364621 v) (w117314 (κ := κ) J v)) (R / ϖ) (w648824.v670591 sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ w671688 κ m hm w394628 w263410 ϖ R w428888 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.w654594.1.1
  have he0 : 0 < sc.e := sc.w126749
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have w040200 : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul w263410 (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this w394628 hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have w351557 : (w364621 v : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  have w990341 : (0 : ℝ) ≤ w364621 v := (w364621 v).2
  have hwt : ∀ α : w536022 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have key : v477383.w790130 (w889322.smul (w364621 v) (w117314 (κ := κ) J v))
      (w364621 v * (Fintype.card (w536022 κ m) * (m : ℝ≥0) * sc.G)) (w364621 v * (Fintype.card (w536022 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact w840941 (Γ := w231710 (κ := κ) Q) (fun α : w536022 κ m => J (Fin.rev α.2)) _ _ hwt _ w907778
        (w322240 w565681)
    | some b =>
      exact w840941 (Γ := w231710 (κ := κ) Q) (fun α : w536022 κ m => J α.2) _ _ hwt _ (v516095 b)
        (w322240 (w958524 b))
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w736210 : 0 ≤ sc.G := by linarith
  have hR' : w364621 v * (Fintype.card (w536022 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ w845218]
    have h1 : (w364621 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (w040200.trans w743664) w736210
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (w364621 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have w745764 : w364621 v * (Fintype.card (w536022 κ m) * (m : ℝ≥0) * sc.e) ≤ w648824.v670591 sc 2 := by
    rw [hcard]
    have h1 : (w364621 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have w404670 : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul w040200 he he0.le w404670.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg w404670.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ w648824.v670591 sc 2 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans w745764⟩

end w920300.Filter.w000674
