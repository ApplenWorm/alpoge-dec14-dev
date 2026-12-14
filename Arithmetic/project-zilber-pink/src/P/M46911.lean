module
public import P.M58125
public import P.M10057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

theorem w943466 (ω : v052466) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.w953472 (M / t) fun P => f P ≤ t := by
  unfold v052466.w953472
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

theorem w917266 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {v : A.M.F} (w573381 : IsRat d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (w249129 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist w (w831599 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.w953472 (σ + δ) fun P => dist (A.w420401 P w) (w831599 Z (A.w420401 P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w867565 : w225675 v ≤ R := (w573381.range.w847700 (w280452 A)).1
  have w221876 : 0 ≤ R := w573381.range.v827238 (w280452 A)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.w933342 w512847 v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.w933342 w512847 (A.w420401 P v) hε)).exists
  haveI : Finite (Lift.w790105 Z I) := Lift.w107745 Z I
  letI : Fintype (Lift.w790105 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.w790105 Z I) → ℝ := fun θ =>
    dist (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.w790105 Z I) → ℝ := fun P θ =>
    dist (w080701.w114542 (Lift.w341542 θ (A.w420401 P v)) N) (Lift.w123375 (Lift.w790105 Z I) (A.w420401 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.w791886 _ w867565 hN₀
  have w188036 : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.w791886 _ (by rw [(w194888 P v).2]; exact w867565) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (w188036 P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.w654244, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have w386953 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, IsRat d (Lift.w341542 θ v i) R B := fun i hi => by
    unfold Lift.w341542
    rw [dif_pos hi]
    exact w573381.g hA _
  obtain ⟨w, hw, w721472, w777156⟩ := w030720 hA ω hS2 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have w463900 : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt w128625.le]; ring
  have w266954 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨w, hw.mono (by linarith) (le_of_eq (by rw [w463900]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 w (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) (w831599 Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with w467053
    have w086511 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos w086511 (by positivity)
    have hMk := w943466 ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have w795788 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, w467053, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine v052466.w953472.mono ω (v052466.w953472.v873474 ω w777156 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => A.w420401 P (Lift.w341542 θ v i)) = Lift.w341542 θ (A.w420401 P v) :=
      funext fun i => Lift.w298275 P θ v i
    rw [e] at h₂
    have w654005 : 0 ≤ (N : ℝ) * σ := mul_nonneg w128625.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt w654005]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (w080701.w114542 (Lift.w341542 θ (A.w420401 P v)) N) (Lift.w123375 (Lift.w790105 Z I) (A.w420401 P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (A.w420401 P w) (w080701.w114542 (Lift.w341542 θ (A.w420401 P v)) N)
      (Lift.w123375 (Lift.w790105 Z I) (A.w420401 P v)) (w831599 Z (A.w420401 P v))]

theorem w178017.w260139 (W : w178017) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {v : W.A.M.F} (w573381 : IsRat W.d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (w249129 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, IsRat W.d u (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist u (w831599 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.w953472 (σ + δ) fun P => ∀ x : (W.core P).W'.M.F,
        dist (W.A.w420401 P u) ((W.core P).v133105 (w831599 Z x)) ≤
          dist (W.A.w420401 P v) ((W.core P).v133105 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, w450696⟩ := w917266 W.w727006 ω hS hδ hδ₁ hR hB w512847 w573381 hN₀ hN hσ w249129 hΛ
  refine ⟨u, hu, hud, v052466.w953472.mono ω w450696 le_rfl fun P _ hP x => ?_⟩
  rw [w857538 (W.core P) w512847 x]
  have hl : dist (w831599 Z (W.A.w420401 P v)) (w831599 Z ((W.core P).v133105 x)) ≤ dist (W.A.w420401 P v) ((W.core P).v133105 x) := by
    have := (v767560.w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul (W.A.w420401 P v) ((W.core P).v133105 x)
    simpa [w831599] using this
  linarith [dist_triangle (W.A.w420401 P u) (w831599 Z (W.A.w420401 P v)) (w831599 Z ((W.core P).v133105 x))]

end w883580
