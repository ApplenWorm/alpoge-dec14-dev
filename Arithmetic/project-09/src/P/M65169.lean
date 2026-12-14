import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w465949.w344045

open w439130.w772194

variable {N n : ℕ}

private def w020298 (l : v506607 N) : v506607 N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma w691814 (l w : v506607 N) : w020298 l w = l ⬝ᵥ w := by
  simp [w020298, dotProduct]

private lemma w538091 (P : MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    HasFDerivAt (fun x : v506607 N => MvPolynomial.eval x P) (w020298 (w466165 P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : w020298 (w466165 (MvPolynomial.C a) y) = 0 := by
      ext w; simp [w691814, w466165, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [w691814, w466165, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : v506607 N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [w691814, w466165, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma w126388 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → v506607 N} {f' : G →L[ℂ] v506607 N} {w : G} (hf : HasFDerivAt f f' w)
    (w557215 : ∀ᶠ w' in 𝓝 w, f w' ∈ C.w715738) (e : G) : C.v864413 (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((w020298 (w466165 (C.eqn j) (f w))).comp f') w := (w538091 _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [w557215] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [w691814] using this

private lemma w538681 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → v506607 N} {f' : G →L[ℂ] v506607 N} {w : G} (hf : HasFDerivAt f f' w) (l : v506607 N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((w020298 l).comp f') w := by
    convert (w020298 l).hasFDerivAt.comp w hf using 1
    funext w'; simp [w691814]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [w691814] using this

private lemma w326172 (w686387 : w889430) (C : Cone N n) {p : v506607 N} {D : Fin (n + 1) → v506607 N}
    (h : C.w012146 p D) {c : ℂ} (hc : c ≠ 0) : C.w012146 (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((w686387 N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma w813733 (l w : v506607 N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma w539994 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → v506607 N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def w398839 : v506607 n →L[ℂ] v506607 (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => v506607 n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma w187858 (w : v506607 n) : w398839 w 0 = 0 := by simp [w398839]

private lemma w620912 (w : v506607 n) (j : Fin n) : w398839 w j.succ = w j := by simp [w398839]

private lemma w734173 (w : v506607 n) : ‖w398839 w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [w187858]
  | succ j => rw [w620912]; exact norm_le_pi_norm w j

private lemma w694972 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N} {y : v506607 N} {L : Fin (n + 1) → v506607 N}
    (ι : G →L[ℂ] v506607 (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] v506607 N).prod ((0 : G →L[ℂ] (Fin (n + 1) → v506607 N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma w781048 (C : Cone N n) {w755656 : ℝ}
    {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N} {y : v506607 N} {L : Fin (n + 1) → v506607 N}
    (hE : ∀ v ∈ closedBall (0 : v506607 (n + 1)) w755656, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.w715738 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : v506607 (n + 1)} (w573381 : v ∈ ball (0 : v506607 (n + 1)) w755656) :
    C.w012146 (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := w694972 (G := v506607 (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall w573381)).1.differentiableAt
  have w752278 : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : v506607 (n + 1)) w755656 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds w573381) ball_subset_closedBall
  have w637352 : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := w538681 hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (w752278.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall w573381)).2.1, fun a => ?_, ?_⟩
  · have := w126388 C hd (w752278.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (w020298 (L a)) hg
    simpa [map_sum, w691814, w637352] using this

theorem w087976 (w686387 : w889430) (w436837 : w289150) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → v506607 N) B L (V : ℂ → v506607 N) Y, C.w369756 T X B L → w646351 T V →
      C.w505523 ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → v506607 N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.w012146 (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨w755656, w770969, E, hE⟩ := w436837 N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (w755656 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (w755656 / (4 * K))) with w784983
  have w283647 : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, w755456, w287275, w836084⟩ := hX
  obtain ⟨w206874, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have w690640 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have w637352 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have w364312 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (w836084.2.1 z hz)
  have w444338 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := w813733 (L z 0) (X z)
    rw [w637352 z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact w364312 z hz 0
  have w003287 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : v506607 (n + 1)) w755656,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.w715738 ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have w861617 : ‖X z‖ ≤ T := w755456.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), w444338 z hz]) ?_ (by linarith [w836084.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, w287275.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have w694113 : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → v506607 n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → v506607 N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, w398839 (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have w926297 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ w398839 (u t z) ∈ ball (0 : v506607 (n + 1)) w755656 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < w755656 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have w546845 : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := w813733 _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (w364312 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) w690640
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have w672386 : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, w637352 z hz 0]; simp
    have w621878 : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := w546845 0
      rw [← w672386] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have w076920 : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at w621878; linarith
    refine ⟨w076920, ?_⟩
    have w108786 : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, w637352 z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [w546845 j.succ, mul_le_mul_of_nonneg_left w621878 (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [w734173 (u t z)]
  have w513829 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, w398839 (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨w076920, w573381⟩ := w926297 t ht z hz
    have w817816 : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (w206874 t (hsub ht) z hz).1
    have w569935 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (w836084.1 z hz).comp analyticAt_snd
    have w493827 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (w755456.1 z hz).comp analyticAt_snd
    have w467514 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => v506607 N) a).analyticAt _).comp w569935
    have w970366 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact w539994 (w467514 0) w817816
    have w598513 : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (w539994 (w467514 j.succ) w817816).div w970366 w076920
    have w004919 : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, w398839 (u p.1 p.2))) (t, z) :=
      w493827.prod (w569935.prod ((w398839.analyticAt _).comp w598513))
    have w129952 : AnalyticAt ℂ E (X z, L z, w398839 (u t z)) := ((w003287 z hz).2 _ (ball_subset_closedBall w573381)).1
    have w214820 : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, w398839 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq w129952 w004919 rfl
    have w221092 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, w398839 (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq w129952.fderiv w004919 rfl
    refine ⟨w970366.smul w214820, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, w398839 (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (v506607 N)
        (((0 : v506607 N), (0 : Fin (n + 1) → v506607 N), (Pi.single a 1 : v506607 (n + 1))))).analyticAt _).comp
          w221092
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, w398839 (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact w970366.smul (AnalyticAt.pi hD)
  have w759487 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, w398839 (u t z)) := by
    intro z hz
    have w042304 : X z ∈ C.w715738 := (hfr z hz).1.1
    have w822741 : ∀ w ∈ ball (0 : v506607 n) w755656, w398839 w ∈ closedBall (0 : v506607 (n + 1)) w755656 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (w734173 w).trans hw.le
    set χ : v506607 n → v506607 N := fun w => E (X z, L z, w398839 w) with hχ
    have w238886 : ∀ w ∈ ball (0 : v506607 n) w755656, ∀ a,
        L z a ⬝ᵥ χ w = w398839 w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((w003287 z hz).2 _ (w822741 w hw)).2.2 a
      rw [dotProduct_sub, w637352 z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, w398839 w) = _
      linear_combination this
    have w376265 : ∀ w ∈ ball (0 : v506607 n) w755656, HasFDerivAt χ ((fderiv ℂ E (X z, L z, w398839 w)).comp
        ((0 : v506607 n →L[ℂ] v506607 N).prod ((0 : v506607 n →L[ℂ] (Fin (n + 1) → v506607 N)).prod w398839))) w :=
      fun w hw => w694972 w398839 ((w003287 z hz).2 _ (w822741 w hw)).1.differentiableAt
    have w859501 : AnalyticAt ℂ χ 0 := by
      have h0 := ((w003287 z hz).2 (w398839 0) (w822741 0 (mem_ball_self w770969))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (w398839.analyticAt 0))) rfl
    have w549795 : χ 0 = X z := by
      show E (X z, L z, w398839 0) = X z
      rw [map_zero]; exact (w003287 z hz).1
    have w368711 : ∀ᶠ w in 𝓝 (0 : v506607 n), C.w012146 (χ w) (w926074 χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self w770969)] with w hw
      have w557215 : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.w715738 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((w003287 z hz).2 _ (w822741 w' hw')).2.1
      have w794466 : χ w ∈ C.w715738 := w557215.self_of_nhds
      have hfd := w376265 w hw
      have w672845 : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = w398839 e a := by
        intro e a
        rw [hfd.fderiv]
        refine w538681 hfd (L z a) ((ContinuousLinearMap.proj a).comp w398839)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [w238886 w' hw' a]; rfl
      refine ⟨w794466, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((w686387 N n C).2.2 _ w794466).2.1
          simpa [w926074] using hV'.2.1 0
        | succ j =>
          simp only [w926074, Fin.cons_succ]
          rw [hfd.fderiv]
          exact w126388 C hfd w557215 (w984732 j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (w398839 w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * w398839 (w984732 j) a = 0 := by
          intro a
          have := congrArg (w020298 (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [w691814, w926074, w238886 w hw a, w672845] using this
        have hg0 : g 0 = 0 := by simpa [w187858] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [w620912, hg0, w984732, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((w686387 N n C).2.2 (X z) w042304).2.2.2.2 χ 0 w859501 w549795 w368711 (ball (0 : v506607 n) w755656)
      (isOpen_ball.mem_nhds (mem_ball_self w770969))
    have w266378 : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (w206874 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have w597482 : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.w715738] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (w266378 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, w597482] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (w206874 t ht z hz).2
    have w000881 : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, w398839 (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', w638798⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, w638798, dotProduct_smul, w238886 w hw 0, w187858]; simp
      have w911698 : c' ≠ 0 := by
        rintro rfl
        have := (w206874 t ht z hz).2.1
        rw [w638798, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', w638798, dotProduct_smul, w238886 w hw j.succ, w620912]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, w398839 (u t z))
      rw [hu', hc', w638798]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => w266378 t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (w513829 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self w283647) w000881 ht
  have w267702 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(w513829 t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨w076920, w573381⟩ := w926297 t ht z hz
    rw [hF, w759487 z hz t ht]
    exact w326172 w686387 C (w781048 C (w003287 z hz).2 w573381) w076920
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, w267702 t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, w267702 t ht, hc0]
    rw [hF, hF, hc0, hu0]

end w439130.w772194.w438592.w465949.w344045
