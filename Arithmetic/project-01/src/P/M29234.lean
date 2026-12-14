import Mathlib
import P.M11457

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w026710.w148827

noncomputable section

open Filter Topology w211692.F w211692.w026710

theorem w829098 : ∀ᶠ m in w947202, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem w635270 {α : Type} {T : ℕ → ℝ} (hT : w211692.GL.w355979 T) {S : w211555 α} (hB : w524132 T S)
    {P : ℕ → α → Prop} (hP : w662836 S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, w304552⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, w304552 x hx⟩

theorem w290016 {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem w524795 {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem w902311 : w211692.w026710.w191406 := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [w780759, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (w290016 _ _) (w524795 _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (w290016 _ _) (w524795 _))
  · simp only [w780759, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (w524795 _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem w801055 : w211692.w026710.w564678 := by
  intro n k c c' pr w413139 a d ζ h l
  obtain ⟨-, -, w286148, w745081⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := w286148 e
    simp only [w269027] at hm
    simp only [w780759, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [w780759, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination w745081 l

theorem w499522 : w211692.w026710.w011811 := by
  intro n k c c' pr w413139 T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, w795422, w588651⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, w795422, w588651⟩
  · have h1 := hr (Sum.inl e)
    simp only [w780759, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [w269027]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [w780759, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem w624404 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {w413139 : Finset (MvPolynomial (w533961 n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : w775746 c c' → ℤ} {ζ : w533961 n k → ℂ} (h : w235409 pr w413139 T a d ζ) : w235409 pr w413139 T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def w626597 {n k : ℕ} (z : w533961 n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem w845949 {n k : ℕ} (z : w533961 n k → ℂ) : w391663 (w626597 z) = z := by
  funext v
  simp [w391663, w626597]

theorem w070628 {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : w391663 x = w391663 y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [w391663] using h1

theorem w095088 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {w413139 : Finset (MvPolynomial (w533961 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : w426494 (w942153 pr w413139 T a) m p) : w177288 pr w413139 (a m) (w391663 p) := by
  obtain ⟨d, ζ, hd, hζ, h0, w713276, hR, hH⟩ := h
  refine ⟨d, fun s => w391663 (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show w391663 (ζ 0) = w391663 p
    rw [h0]
  · intro w000881
    apply w713276
    filter_upwards [w000881] with s hs
    exact w070628 hs

theorem w245664 : w211692.w026710.w079000 := by
  intro H n k c c' pr w413139 ε hε
  classical
  by_contra w713276
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (w421579 : Finset (w533961 n k → ℂ)),
      (∀ ζ ∈ w421579, ∃ d : w775746 c c' → ℤ, w235409 pr w413139 T a d ζ) ∧ c0 * T ^ ε < (w421579.card : ℝ) ∧
      ∀ p ∈ w421579, ¬ w177288 pr w413139 a p := by
    intro c0
    by_contra h'
    apply w713276
    refine ⟨c0, fun T hT a w421579 w935674 hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, w421579, w935674, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T w857782 a w421579 w935674 hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using w935674
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : v623521 (n + k) 0 := fun m => (w421579 m).image (fun z => (w626597 z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → w775746 c c' → ℤ :=
    fun m x => if h : w391663 x.1 ∈ w421579 m then G m (w391663 x.1) h else 0
  refine H n k c c' pr w413139 T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (w857782 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) w947202 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : w391663 x.1 ∈ w421579 m := by
      rw [← hzx, w845949]
      exact hz
    have hg : g m x = G m (w391663 x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show w235409 pr w413139 (T' m) (a m) (g m x) (w391663 x.1)
      rw [hg]
      exact w624404 (le_max_left _ _) (hG m _ hx1)
    · intro w636541
      exact hA m _ hx1 (w095088 w636541)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [w829098] with m hm
    have hcard : (S m).card = (w421579 m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => w391663 x.1) hzw
      simpa [w845949] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have w706548 : 1 ≤ T m ^ ε := Real.one_le_rpow (w857782 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) w706548
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (w857782 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem w722223 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have w018422 : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def w729616 {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if w435135 T m < (x.1 j).im then 0 else if (x.1 j).im < -w435135 T m then 1 else 2

theorem w189106 (T : ℕ → ℝ) (m : ℕ) : 0 ≤ w435135 T m := by
  unfold w435135
  positivity

theorem w463741 : w211692.w026710.w916350 := by
  intro hP n k c c' pr w413139 T a S g hT w829054 w886819 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → v623521 (n + k) 0 :=
    fun P m => (S m).filter (fun x => w729616 T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F w886819
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, w729616 T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, w593010⟩ := w635270 hT hb (w758804 w829054 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := w593010.1.2.2.2.2 i
      simpa [w391663] using h1
    have hp1 : w729616 T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold w729616 at hp1
    have hL := w189106 T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have w869464 : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ w211692.GL.w683389 T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : w729616 T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold w729616 at hy2
      have hb2 : |(y.1 j).im| ≤ w435135 T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (w722223 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : w729616 T m x j = P j := congrFun (hpat m x hx) j
    unfold w729616 at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show w435135 T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show w435135 T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (w869464 hpj.symm).elim

section w366016

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ}

theorem w298013 {f g : ℕ → X N ℓ → ℂ} (h : w670009 T S f) (e : f = g) : w670009 T S g := e ▸ h

theorem w025014 (w310858 : w463443) (hT : Tendsto T w947202 atTop) : w670009 T S (fun _ _ => (1 : ℂ)) :=
  (w310858 N ℓ T hT S).1

theorem w147209 (w310858 : w463443) (hT : Tendsto T w947202 atTop) (i : Fin N) :
    w670009 T S (fun _ x => x.1 i) :=
  (w310858 N ℓ T hT S).2 i

theorem w161760 (w932243 : w328232) (hT : Tendsto T w947202 atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : w670009 T S f) : w670009 T S (fun m x => a m * f m x) := w932243 N ℓ T hT S a f hf

theorem w212382 (w932243 : w328232) (w310858 : w463443) (hT : Tendsto T w947202 atTop) (a : ℕ → ℂ) :
    w670009 T S (fun m _ => a m) :=
  w298013 (w161760 w932243 hT a (w025014 w310858 hT)) (by funext m x; simp)

theorem w581404 (w984677 : w366484) (hT : Tendsto T w947202 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : w670009 T S f)
    (hg : w670009 T S g) : w670009 T S (fun m x => f m x + g m x) := w984677 N ℓ T hT S f g hf hg

theorem w496093 (h1b : w240865) (hT : Tendsto T w947202 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : w670009 T S f)
    (hg : w670009 T S g) : w670009 T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem w271781 (w984677 : w366484) (w932243 : w328232) (hT : Tendsto T w947202 atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : w670009 T S f) (hg : w670009 T S g) : w670009 T S (fun m x => f m x - g m x) :=
  w298013 (w581404 w984677 hT hf (w161760 w932243 hT (fun _ => -1) hg)) (by funext m x; ring)

theorem w975280 (w984677 : w366484) (w932243 : w328232) (w310858 : w463443) (hT : Tendsto T w947202 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, w670009 T S (f i)) :
    w670009 T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact w298013 (w212382 w932243 w310858 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact w298013 (w581404 w984677 hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem w397978 (h1b : w240865) (w310858 : w463443) (hT : Tendsto T w947202 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, w670009 T S (f i)) :
    w670009 T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact w298013 (w025014 w310858 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact w298013 (w496093 h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem w378745 (h1b : w240865) (w310858 : w463443) (hT : Tendsto T w947202 atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : w670009 T S f) (k : ℕ) : w670009 T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact w298013 (w025014 w310858 hT) (by funext m x; simp)
  | succ k ih => exact w298013 (w496093 h1b hT ih hf) (by funext m x; ring)

theorem w486158 (w984677 : w366484) (h1b : w240865) (w932243 : w328232) (w310858 : w463443)
    (hT : Tendsto T w947202 atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, w670009 T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    w670009 T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine w975280 w984677 w932243 w310858 hT A _ fun d _ => ?_
  exact w161760 w932243 hT (fun m => (Q m).coeff d)
    (w397978 h1b w310858 hT Finset.univ _ fun k _ => w378745 h1b w310858 hT (ha k) (d k))

theorem w983298 (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : w670009 T S (fun m x => A m * w221971 (L x.1)) := by
  let π : w478944 ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    w427085 := fun _ j => Fin.elim0 j
    w378891 := tendsto_const_nhds }
  refine ⟨π, fun w => w221971 (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.v885041 m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.v885041 m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => w221971 (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end w366016

def w416649 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def w188366 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem w070176 : AnalyticOnNhd ℂ w416649 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem w032145 : AnalyticOnNhd ℂ w188366 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem w990198 (w : ℂ) : Function.Periodic.qParam 1 w = w221971 w := by
  simp [Function.Periodic.qParam, w221971]

theorem w166344 (τ : UpperHalfPlane) : w416649 (w221971 τ) = ModularForm.E₄ τ := by
  rw [← w990198]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem w975148 (τ : UpperHalfPlane) : w188366 (w221971 τ) = ModularForm.discriminant τ := by
  rw [← w990198]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem w183635 (w : ℂ) : ‖w221971 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [w221971, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem w688246 (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖w221971 w‖ ≤ 1 / 2 := by
  rw [w183635]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem w621407 (a b : ℂ) : w221971 (a + b) = w221971 a * w221971 b := by
  unfold w221971
  rw [mul_add, Complex.exp_add]

theorem w457341 (w : ℂ) : w221971 w ≠ 0 := Complex.exp_ne_zero _

section w845688

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem w972675
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (w554030 j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem w243758
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [w972675 μ μ' κ κ' w554030 j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem w688297
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [w972675 μ μ' κ κ' w554030]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem w991941 (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (w217862 : Submodule.span ℚ (Set.range μ) = Λ)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have w573381 := w688297 μ μ' κ κ' w554030 (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := w573381
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← w217862]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have w421561 : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, w421561⟩
  have w671926 : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [w421561]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := w573381
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A w671926 k

end w845688

theorem w401571 {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem w072324 {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem w350864 (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem w709473 {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, w350864]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem w882621 {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev w223648 (c c' s' ℓ : ℕ) : Type := w775746 c c' ⊕ Fin s' ⊕ Fin ℓ

def w134006 {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → w775746 c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    w223648 c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev w700118 {n k : ℕ} (c c' : ℕ) (w413139 : Finset (MvPolynomial (w533961 n k) ℂ)) : Type :=
  w775746 c c' ⊕ {F // F ∈ w413139} ⊕ Fin c ⊕ Fin c'

structure w688233 (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  w413139 : Finset (MvPolynomial (w533961 n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → w775746 c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : w775746 c c' → ℕ → MvPolynomial (w775746 c c') ℂ

namespace w688233

variable {n k c c' : ℕ} (cd : w688233 n k c c')

def w417231 : ℕ := Fintype.card (w223648 c c' cd.s' cd.ℓ)

def w986635 : w223648 c c' cd.s' cd.ℓ ≃ Fin cd.w417231 := Fintype.equivFin _

def w353116 : w223648 c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := w134006 cd.T cd.g cd.μ cd.μ'

def w525304 (y : X cd.w417231 cd.ℓ) (p : w223648 c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.w986635 p)

def w842641 (m : ℕ) (x : X (n + k) 0) (p : w223648 c c' cd.s' cd.ℓ) : ℂ :=
  cd.w353116 p m x - cd.w353116 p m (cd.x0 m)

def w270133 (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def v602423 (m : ℕ) (x : X (n + k) 0) : X cd.w417231 cd.ℓ :=
  (fun q => cd.w842641 m x (cd.w986635.symm q), cd.w270133 x)

def w586492 (m : ℕ) (e : w775746 c c') : ℤ := cd.g m (cd.x0 m) e

def w284914 (m : ℕ) (y : X cd.w417231 cd.ℓ) (e : w775746 c c') : ℂ :=
  ((cd.w586492 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.w525304 y (Sum.inl e)

def v138830 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def v514491 (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.v138830 m j

def w465394 (m : ℕ) : Fin cd.ℓ → ℂ := cd.w270133 (cd.x0 m)

def w480404 (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.v514491 m i

def w735633 (j : Fin (n + k)) : (Fin cd.w417231 → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.w986635 (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def w954871 (j : Fin (n + k)) : X cd.w417231 cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.w735633 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.w417231 cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.w480404 m j + cd.w954871 j y

def w982633 : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.w954871 j

def w014357 (m : ℕ) (t : Fin cd.w417231 → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.w480404 m j + cd.w735633 j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.w465394 m i + ((cd.T m : ℝ) : ℂ) * t (cd.w986635 (Sum.inr (Sum.inr i))))

def w745081 (m : ℕ) : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def w555943 (m : ℕ) (y : X cd.w417231 cd.ℓ) (i : Fin n) : ℂ := w221971 (cd.zeta m y (Fin.castAdd k i))

def w493302 (m : ℕ) (y : X cd.w417231 cd.ℓ) (j : Fin k) : ℂ :=
  w221971 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def v236714 (D : ℕ) (m : ℕ) (y : X cd.w417231 cd.ℓ) : w533961 n k → ℕ → ℂ
  | Sum.inl i, e => (w416649 (cd.w555943 m y i) ^ 3) ^ e * w188366 (cd.w555943 m y i) ^ (D - e)
  | Sum.inr j, e => cd.w493302 m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def v490912 (D : ℕ) (m : ℕ) (y : X cd.w417231 cd.ℓ) : w533961 n k → ℂ
  | Sum.inl i => w188366 (cd.w555943 m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.w493302 m y j ^ D

def w626980 (F : MvPolynomial (w533961 n k) ℂ) (m : ℕ) (y : X cd.w417231 cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.v236714 F.totalDegree m y v (d v)

def w605166 : w700118 c c' cd.w413139 → ℕ → X cd.w417231 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.w284914 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.w626980 F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.w284914 m y (Sum.inl (e, 0, 0)) * cd.w014357 m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.w284914 m y (Sum.inl (e, 0, 1)) - cd.w014357 m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.w284914 m y (Sum.inl (e, 1, 0)) * cd.w014357 m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.w284914 m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.w014357 m y.1 (Fin.natAdd n j) - cd.w284914 m y (Sum.inr l)

def w196953 : v514832 (w942153 cd.pr cd.w413139 cd.T cd.a) where
  w417231 := cd.w417231
  ℓ := cd.ℓ
  w342662 := cd.ℓ
  w173738 := Fintype.card (w700118 c c' cd.w413139)
  emb := cd.v602423
  w334975 := cd.w284914
  zeta := cd.zeta
  f := fun q => cd.w605166 ((Fintype.equivFin (w700118 c c' cd.w413139)).symm q)
  h := cd.w745081
  eg := fun e => cd.w986635 (Sum.inl e)
  w586492 := cd.w586492
  w271790 := cd.μ'

theorem w485082 (m : ℕ) (x : X (n + k) 0) (p : w223648 c c' cd.s' cd.ℓ) :
    cd.w525304 (cd.v602423 m x) p = cd.w842641 m x p := by
  simp [w525304, v602423]

theorem w841342 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem w688875 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.w284914 m (cd.v602423 m x) = w519884 (cd.g m x) := by
  funext e
  have w404670 := cd.w841342 hT m
  simp only [w284914, w485082, w842641, w353116, w134006, w586492, w519884]
  field_simp
  ring

theorem w436534 (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.v514491 m i + cd.w525304 (cd.v602423 m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [w485082]
  simp only [w842641, w353116, w134006, v514491, v138830]
  ring

theorem w203284 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.w465394 m l + ((cd.T m : ℝ) : ℂ) * cd.w525304 (cd.v602423 m x) (Sum.inr (Sum.inr l)) = cd.w270133 x l := by
  have w404670 := cd.w841342 hT m
  rw [w485082]
  simp only [w842641, w353116, w134006, w465394, w270133]
  field_simp
  ring

theorem w478535 (j : Fin (n + k)) (y : X cd.w417231 cd.ℓ) :
    cd.w954871 j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.w525304 y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem w038085 (m : ℕ) (y : X cd.w417231 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.w480404 m j + cd.w735633 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, w954871, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem w307309 (m : ℕ) (y : X cd.w417231 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.v514491 m i + cd.w525304 y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, w478535, w480404]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem w651394 (m : ℕ) (y : X cd.w417231 cd.ℓ) : cd.zeta m y = cd.w480404 m + cd.w982633 y := by
  funext j
  simp [zeta, w982633]

theorem w547990
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.v602423 m x) = x.1 := by
  funext j
  rw [w307309]
  simp_rw [cd.w436534 m x]
  exact w243758 cd.μ cd.μ' cd.κ cd.κ' w554030 x.1 j

theorem w041919 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.w745081 m (cd.v602423 m x) = cd.w465394 m := by
  funext l
  have h1 := cd.w203284 hT m x l
  simp only [w525304] at h1
  show cd.w270133 x l - ((cd.T m : ℝ) : ℂ) * (cd.v602423 m x).1 (cd.w986635 (Sum.inr (Sum.inr l))) = cd.w465394 m l
  linear_combination -h1

theorem w509710 (m : ℕ) (y : X cd.w417231 cd.ℓ) (hh : cd.w745081 m y = cd.w465394 m) :
    cd.w014357 m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.w465394 m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inr (Sum.inr i))) = cd.w465394 m i at h1
    linear_combination h1
  rw [w038085]
  simp only [w014357, e]

theorem w704992 (x : Fin (n + k) → ℂ) (i : Fin n) : w391663 x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [w391663]

theorem w172594 (x : Fin (n + k) → ℂ) (j : Fin k) : w391663 x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [w391663]

theorem w041083 (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (w533961 n k) ℂ)
    (m : ℕ) (y : X cd.w417231 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.w626980 F m y = MvPolynomial.eval (v482476 (w391663 (cd.zeta m y))) F *
      ∏ v, cd.v490912 F.totalDegree m y v := by
  rw [w626980, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := w401571 hd v
  rcases v with i | j
  · simp only [v236714, v490912, v482476, Sum.elim_inl, w704992, w555943]
    have e1 : w416649 (w221971 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      w166344 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : w188366 (w221971 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      w975148 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have w713276 := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, w211692.w478872, dif_pos (h i), w099071.w796585]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ w713276)]
  · simp only [v236714, v490912, v482476, Sum.elim_inr, w172594, w493302]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : w221971 (cd.zeta m y (Fin.natAdd n j)) *
          w221971 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← w621407]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [w221971]
      generalize w221971 (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize w221971 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem w840922 (m : ℕ) (y : X cd.w417231 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : w533961 n k) : cd.v490912 D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [v490912, w555943]
    rw [w975148 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [v490912]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (w457341 _)

end w688233

namespace w688233

variable {n k c c' : ℕ} (cd : w688233 n k c c')

def w376776 (m : ℕ) (x : X (n + k) 0) : Prop :=
  w235409 cd.pr cd.w413139 (cd.T m) (cd.a m) (cd.g m x) (w391663 x.1) ∧
    ∀ e, MvPolynomial.eval (w519884 (cd.g m x)) (cd.Pm e m) = 0

def w300491 (S' : v623521 (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.w376776 m x

theorem w543241 {S' : v623521 (n + k) 0} {m : ℕ} {y : X cd.w417231 cd.ℓ} :
    y ∈ cd.w196953.w715144 S' m ↔ ∃ x ∈ S' m, cd.v602423 m x = y := by
  simp only [v514832.w715144, w196953]
  exact Finset.mem_image

theorem w674189 {S' : v623521 (n + k) 0} {P : ℕ → X cd.w417231 cd.ℓ → Prop}
    (h : w662836 S' (fun m x => P m (cd.v602423 m x))) : w662836 (cd.w196953.w715144 S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.w543241.1 hy
    exact hm x hx

theorem w770439 (hT : ∀ m, 1 ≤ cd.T m)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.w014357 m (cd.v602423 m x).1 = x.1 := by
  rw [cd.w509710 m _ (cd.w041919 hT m x), cd.w547990 w554030]

theorem w242019 (hT : ∀ m, 1 ≤ cd.T m)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : v623521 (n + k) 0)
    (w167635 : ∀ᶠ m in w947202, cd.w300491 S' m) (G : w700118 c c' cd.w413139) :
    w662836 S' (fun m x => cd.w605166 G m (cd.v602423 m x) = 0) := by
  filter_upwards [w167635] with m hm x hx
  obtain ⟨w512847, hP⟩ := hm.2 x hx
  obtain ⟨⟨w391614, hIm, w286148, w745081⟩, -, -, -, -⟩ := w512847
  rcases G with e | F | e | l
  · simp only [w605166]
    rw [cd.w688875 hT]
    exact hP e
  · simp only [w605166]
    have w588651 : ∀ i, 0 < (cd.zeta m (cd.v602423 m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.w547990 w554030]
      have := hIm i
      rwa [w704992] at this
    rw [cd.w041083 hsq F.1 m _ w588651, cd.w547990 w554030, w391614 F.1 F.2, zero_mul]
  · simp only [w605166]
    rw [cd.w770439 hT w554030, cd.w688875 hT]
    have hM := (w286148 e).2.1
    simp only [w269027, w704992] at hM
    linear_combination hM
  · simp only [w605166]
    rw [cd.w770439 hT w554030, cd.w688875 hT]
    have hL := w745081 l
    simp only [w172594] at hL
    linear_combination hL

theorem w887507 (m : ℕ) (y : X cd.w417231 cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.w480404 m j +
      (((cd.sq j : ℚ) : ℂ) • cd.w735633 j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [w038085, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w726383 (w984677 : w366484) (h1b : w240865) (w932243 : w328232) (w310858 : w463443) (w414016 : w211692.GL.w355979 cd.T)
    (hq : w211692.GL.w141807) (S'' : v623521 cd.w417231 cd.ℓ) (hbase : Base cd.T S'')
    (w048022 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in w947202, ‖w221971 (cd.w480404 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      w662836 S'' (fun m y => w435135 cd.T m < (cd.w480404 m (Fin.castAdd k i) + cd.w735633 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (w031407 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      w662836 S'' (fun m y => w435135 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (w795580 : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : w700118 c c' cd.w413139) :
    w670009 cd.T S'' (cd.w605166 G) := by
  have hT := w414016.1
  have w337249 : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (w414016.2 m)
  have w592850 : ∀ p, w670009 cd.T S'' (fun _ y => cd.w525304 y p) := fun p => w147209 w310858 hT (cd.w986635 p)
  have aG : ∀ e, w670009 cd.T S'' (fun m y => cd.w284914 m y e) := fun e =>
    w581404 w984677 hT (w212382 w932243 w310858 hT _) (w161760 w932243 hT _ (w592850 _))
  have w967804 : ∀ j, w670009 cd.T S'' (fun _ y => cd.w735633 j y.1) := fun j =>
    w298013 (w975280 w984677 w932243 w310858 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.w525304 y (Sum.inr (Sum.inl i)))
      fun i _ => w161760 w932243 hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (w592850 _)) (by funext m y; rfl)
  have w627666 : ∀ j, w670009 cd.T S'' (fun m y => cd.w014357 m y.1 j) := by
    intro j
    refine w298013 (w581404 w984677 hT (w581404 w984677 hT (w212382 w932243 w310858 hT
      (fun m => cd.w480404 m j)) (w967804 j)) (w975280 w984677 w932243 w310858 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.w465394 m i + ((cd.T m : ℝ) : ℂ) *
          cd.w525304 y (Sum.inr (Sum.inr i))))
        fun i _ => w161760 w932243 hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (w581404 w984677 hT (w212382 w932243 w310858 hT (fun m => cd.w465394 m i))
            (w161760 w932243 hT (fun m => ((cd.T m : ℝ) : ℂ)) (w592850 _))))) ?_
    funext m y
    rfl
  have w712124 : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      w670009 cd.T S'' (fun m y => φ (cd.w555943 m y i)) := by
    intro φ hφ i
    refine w298013 (hq cd.w417231 cd.ℓ cd.T w414016 S'' hbase (fun m => cd.w480404 m (Fin.castAdd k i))
      (cd.w735633 (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (w048022 i)) ?_
    funext m y
    rw [w555943, w038085]
  have w959806 : ∀ j, w670009 cd.T S'' (fun m y => cd.w493302 m y j) := by
    intro j
    rcases w031407 j with h0 | h1
    · refine w298013 (w983298 w337249 (fun m => w221971 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.w480404 m (Fin.natAdd n j))) (fun m => w457341 _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.w735633 (Fin.natAdd n j))) ?_
      funext m y
      rw [w493302, cd.w887507, ← w621407]
      congr 1
      simp [h0]
    · have w500537 : w662836 S'' (fun m y => w435135 cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.w480404 m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.w735633 (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : w435135 cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.w887507] at h2
        exact h2
      refine w298013 (hq cd.w417231 cd.ℓ cd.T w414016 S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.w480404 m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.w735633 (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr w500537)) ?_
      funext m y
      rw [w493302, cd.w887507]
      rfl
  rcases G with e | F | e | l
  · exact w298013 (w486158 w984677 h1b w932243 w310858 hT (fun e' m y => cd.w284914 m y e') aG
      (fun m => cd.Pm e m) δ (fun m => w795580 e m)) (by funext m y; rfl)
  · refine w975280 w984677 w932243 w310858 hT _ _ fun d _ => w161760 w932243 hT _ ?_
    refine w397978 h1b w310858 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact w298013 (w496093 h1b hT (w378745 h1b w310858 hT
        (w378745 h1b w310858 hT (w712124 w416649 w070176 i) 3) _) (w378745 h1b w310858 hT (w712124 w188366 w032145 i) _))
        (by funext m y; rfl)
    · exact w298013 (w378745 h1b w310858 hT (w959806 j) _) (by funext m y; rfl)
  · exact w298013 (w271781 w984677 w932243 hT (w581404 w984677 hT
      (w496093 h1b hT (aG _) (w627666 _)) (aG _))
      (w496093 h1b hT (w627666 _) (w581404 w984677 hT (w496093 h1b hT (aG _) (w627666 _)) (aG _))))
      (by funext m y; rfl)
  · exact w298013 (w271781 w984677 w932243 hT (w975280 w984677 w932243 w310858 hT Finset.univ _
      fun j _ => w161760 w932243 hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (w627666 _)) (aG _))
      (by funext m y; rfl)

end w688233

namespace w688233

variable {n k c c' : ℕ} (cd : w688233 n k c c')

def w496529 : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def w149995 : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem w928250 : 0 ≤ cd.w496529 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w007603 : 0 ≤ cd.w149995 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w837915 (j : Fin (n + k)) (t : Fin cd.w417231 → ℂ) : ‖cd.w735633 j t‖ ≤ cd.w496529 * ‖t‖ := by
  have h1 : ‖cd.w735633 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.w986635 (Sum.inr (Sum.inl i)))‖ := w709473 (cd.κ j) _
  have h2 : ‖fun i => t (cd.w986635 (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.w735633 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.w496529 * ‖t‖ := mul_le_mul_of_nonneg_right (w882621 cd.κ j) (norm_nonneg _)

theorem w299799 (j : Fin (n + k)) (y : X cd.w417231 cd.ℓ) : ‖cd.w954871 j y‖ ≤ (cd.w496529 + cd.w149995) * ‖y‖ := by
  have e : cd.w954871 j y = cd.w735633 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.w837915 j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.w149995 * ‖y.2‖ :=
    (w709473 (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (w882621 cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.w735633 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.w735633 j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.w496529 * ‖y.1‖ + cd.w149995 * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.w496529 * ‖y‖ + cd.w149995 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.w928250)
        (mul_le_mul_of_nonneg_left h4 cd.w007603)
    _ = (cd.w496529 + cd.w149995) * ‖y‖ := by ring

theorem w739141 (y : X cd.w417231 cd.ℓ) : ‖cd.w982633 y‖ ≤ (cd.w496529 + cd.w149995) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.w928250 cd.w007603)
    (norm_nonneg _))).2 fun j => cd.w299799 j y

theorem w273156 (w421401 : Tendsto cd.T w947202 atTop) :
    ∃ C : ℝ, ∀ᶠ m in w947202, ∃ (w065344 : Fin (n + k) → ℂ) (w061356 : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = w065344 + w061356 x) ∧ ∀ x, ‖w061356 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [w421401.eventually_ge_atTop (cd.w496529 + cd.w149995)] with m hm
  refine ⟨cd.w480404 m, cd.w982633, fun x => cd.w651394 m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.w739141 x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem w120582
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.v602423 m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.w547990 w554030 m x, ← cd.w547990 w554030 m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem w665237 (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (w217862 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.w417231 cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [w307309]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.v514491 m k + cd.w525304 y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.v514491 m k + cd.w525304 y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [w072324 (fun j => cd.μ' i j) cd.κ (fun k => cd.v514491 m k + cd.w525304 y (Sum.inr (Sum.inl k))),
    w072324 (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := w991941 cd.μ cd.μ' cd.κ cd.κ' Λ hli w217862 w554030 hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem w773378 (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.w417231 cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.w417231 cd.ℓ => cd.zeta m y j) = fun y => cd.w480404 m j + cd.w954871 j y := rfl
  rw [this]
  exact continuous_const.add (cd.w954871 j).continuous_of_finiteDimensional

theorem w019723 (m : ℕ) (e : w775746 c c') :
    Continuous fun y : X cd.w417231 cd.ℓ => cd.w284914 m y e := by
  have : (fun y : X cd.w417231 cd.ℓ => cd.w284914 m y e) =
      fun y => ((cd.w586492 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem w386143 (hT : ∀ m, 1 ≤ cd.T m) (S' : v623521 (n + k) 0) :
    ∀ᶠ m in w947202, ∀ x ∈ cd.w196953.w715144 S' m, ∀ x' ∈ cd.w196953.w715144 S' m, cd.w196953.h m x = cd.w196953.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.w543241.1 hy
  obtain ⟨x', -, rfl⟩ := cd.w543241.1 hy'
  show cd.w745081 m (cd.v602423 m x) = cd.w745081 m (cd.v602423 m x')
  rw [cd.w041919 hT, cd.w041919 hT]

theorem w215513 (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in w947202, ∀ x x' : X cd.w417231 cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.w745081 m x - cd.w745081 m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have w857782 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have w503105 : y.2 - y'.2 = w.2 := rfl
  have w291673 : cd.w745081 m y - cd.w745081 m y' = cd.w745081 m w := by rw [hw, map_sub]
  rw [hw1, w503105, w291673]
  have w517172 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.w745081 m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.w745081 m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.w986635 (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.w745081 m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.w986635 (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.w745081 m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.w986635 (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.w745081 m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, w517172]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have w573381 : ‖w.2‖ ≤ ‖cd.w745081 m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.w745081 m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right w857782 ha]

theorem w433307 {m : ℕ} {y : X cd.w417231 cd.ℓ} (hf : ∀ i, cd.w196953.f i m y = 0) (G : w700118 c c' cd.w413139) :
    cd.w605166 G m y = 0 := by
  have := hf (Fintype.equivFin (w700118 c c' cd.w413139) G)
  simpa [w196953] using this

end w688233

namespace w688233

variable {n k c c' : ℕ} (cd : w688233 n k c c')

theorem w186178 (hT : ∀ m, 1 ≤ cd.T m)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : v623521 (n + k) 0)
    (w167635 : ∀ᶠ m in w947202, cd.w300491 S' m) :
    ∀ᶠ m in w947202, ∀ x₀ ∈ cd.w196953.w715144 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.w196953.f i m x = 0) →
      cd.w196953.h m x = cd.w196953.h m x₀ →
        (w942153 cd.pr cd.w413139 cd.T cd.a).w287700 m (cd.w196953.w334975 m x) (cd.w196953.zeta m x) := by
  filter_upwards [w167635] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.w543241.1 hy₀
  obtain ⟨w512847, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, w286148, -⟩, -, -, -, -⟩ := w512847
  have w333658 := cd.w547990 w554030 m x
  have hg0 := cd.w688875 hT m x
  have w201453 : ∀ᶠ y in 𝓝 (cd.v602423 m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.v602423 m x) (Fin.castAdd k i)).im := by
      rw [w333658]
      have := hIm i
      rwa [w704992] at this
    exact ((Complex.continuous_im.comp (cd.w773378 m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.v602423 m x), ∀ e : Fin c,
      cd.w284914 m y (Sum.inl (e, 0, 0)) * cd.w284914 m y (Sum.inl (e, 1, 1)) -
        cd.w284914 m y (Sum.inl (e, 0, 1)) * cd.w284914 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.w284914 m y (Sum.inl (e, 0, 0)) * cd.w284914 m y (Sum.inl (e, 1, 1)) -
        cd.w284914 m y (Sum.inl (e, 0, 1)) * cd.w284914 m y (Sum.inl (e, 1, 0)) :=
      ((cd.w019723 m _).mul (cd.w019723 m _)).sub
        ((cd.w019723 m _).mul (cd.w019723 m _))
    have h0 : cd.w284914 m (cd.v602423 m x) (Sum.inl (e, 0, 0)) * cd.w284914 m (cd.v602423 m x) (Sum.inl (e, 1, 1)) -
        cd.w284914 m (cd.v602423 m x) (Sum.inl (e, 0, 1)) * cd.w284914 m (cd.v602423 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (w286148 e).1
    exact hc.continuousAt.eventually_ne h0
  have w553272 : ∀ᶠ y in 𝓝 (cd.v602423 m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.w284914 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.w284914 m (cd.v602423 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (w286148 e).2.2 he
      exact ((cd.w019723 m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [w201453, h_det, w553272] with y w588651 w557112 w672386 hf hh
  have hfG := cd.w433307 hf
  change cd.w745081 m y = cd.w745081 m (cd.v602423 m x) at hh
  have hzf : cd.w014357 m y.1 = cd.zeta m y := cd.w509710 m y (hh.trans (cd.w041919 hT m x))
  show w878056 cd.pr cd.w413139 (cd.a m) (cd.w284914 m y) (w391663 (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨w557112 e, ?_, w672386 e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [w605166] at h1
    rw [cd.w041083 hsq F m y w588651] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.w840922 m y w588651 _ v)
  · rw [w704992]
    exact w588651 i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [w605166] at h2
    rw [hzf] at h2
    simp only [w269027, w704992]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [w605166] at h3
    rw [hzf] at h3
    simp only [w172594]
    linear_combination h3

theorem w996626 (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (w217862 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (w554030 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun w186285 : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + w186285.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * w186285.2 i)
    (S' : v623521 (n + k) 0) :
    ∀ᶠ m in w947202, ∀ x₀ ∈ cd.w196953.w715144 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.w196953.f i m x = 0) →
      cd.w196953.h m x = cd.w196953.h m x₀ → cd.w196953.w334975 m x = cd.w196953.w334975 m x₀ →
        cd.w196953.zeta m x = cd.w196953.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.w745081 m y = cd.w745081 m y₀ at hh
  change cd.w284914 m y = cd.w284914 m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have w404670 := cd.w841342 hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.w665237 Λ hli w217862 w554030 hcomp m y, cd.w665237 Λ hli w217862 w554030 hcomp m y₀, hz]
  have hτ : (fun i => cd.w525304 y (Sum.inr (Sum.inl i))) = fun i => cd.w525304 y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.v514491 m) (fun i => cd.w525304 y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.w525304 y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.w307309 m y j
        have e2 := cd.w307309 m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.w986635.surjective q
    change cd.w525304 y p = cd.w525304 y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [w284914] at this
      exact mul_left_cancel₀ w404670 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.w986635 (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ w404670 (sub_right_injective this)
  exact Prod.ext h1 h2

end w688233

theorem w664173 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {w413139 : Finset (MvPolynomial (w533961 n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : w775746 c c' → ℤ} {y : Fin (n + k) → ℂ} (h : w235409 pr w413139 T a d (w391663 y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [w391663, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem w206608 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {w413139 : Finset (MvPolynomial (w533961 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : v623521 (n + k) 0} {g : ℕ → X (n + k) 0 → w775746 c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (w857782 : ∀ m, 1 ≤ T m) (w779249 : w662836 S (fun m x => w235409 pr w413139 (T m) (a m) (g m x) (w391663 x.1)))
    (hμ : ∀ i, μ i ∈ w211692.GL.Loc T S) (p : w223648 c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in w947202, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖w134006 T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have w022006 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (w857782 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [w779249] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have w337249 : 0 < T m := by linarith [w857782 m]
    simp only [w134006, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w337249]
    exact ((div_le_one w337249).2 hb).trans (w022006 m)
  · have hL : μ i ∈ w211692.GL.w683389 T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, w779249] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have w512847 := hr x hx
    simp only [w134006]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have w795422 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have w588651 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (w664173 w512847 j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [w022006 m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [w795422, w588651]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := w022006 m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [w779249] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have w337249 : 0 < T m := by linarith [w857782 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg w337249.le).2 fun j => (w664173 (hm x hx) j).1
    simp only [w134006, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w337249, div_le_iff₀ w337249]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          w709473 _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (w022006 m)) w337249.le

theorem w791005 : w211692.w026710.w580103 := by
  intro hcell hq w156263 w984677 h1b w932243 w310858 w807248 pf pc n k c c' pr w413139 T a S g σ w414016 w829054 w886819 hσ w401600
    w859586 Pm δ w795580 w022361
  obtain ⟨s', ℓ, μ, μ', κ, κ', w721173, hli, w217862, w554030, w528198, hcomp, w366788⟩ :=
    w156263 (n + k) (w211692.GL.Loc T S)
  have w857782 : ∀ m, 1 ≤ T m := w414016.2
  have w421401 : Tendsto T w947202 atTop := w414016.1
  have hμ : ∀ i, μ i ∈ w211692.GL.Loc T S := fun i => w217862 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w779249 : w662836 S (fun m x => w235409 pr w413139 (T m) (a m) (g m x) (w391663 x.1)) :=
    w251443 w829054 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, w529567, w018422, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T w414016 S
    (Fintype.card (w223648 c c' s' ℓ))
    (fun q => w134006 T g μ μ' ((Fintype.equivFin (w223648 c c' s' ℓ)).symm q))
    (fun q => w206608 μ μ' w857782 w779249 hμ _) w886819
  let cd : w688233 n k c c' :=
    ⟨pr, w413139, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have w539995 : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have w167635 : ∀ᶠ m in w947202, cd.w300491 S' m := by
    filter_upwards [hx0, w779249, Filter.eventually_all.2 w022361] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.w196953.w715144 S') := by
    refine ⟨η', w018422, cd.w674189 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [w857782 m]) _)).2
      fun q => hm q x hx
  have w048022 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in w947202, ‖w221971 (cd.w480404 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      w662836 (cd.w196953.w715144 S') (fun m y => w435135 cd.T m < (cd.w480404 m (Fin.castAdd k i) +
        cd.w735633 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ w211692.GL.Loc T S
    · left
      have hk := (w528198 _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, w779249] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.w480404 m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := w243758 μ μ' κ κ' w554030 (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have w588651 := hz.2.2.2.2 i
      rw [w688233.w704992] at w588651
      exact w688246 _ w588651
    · right
      refine cd.w674189 ?_
      filter_upwards [w758804 (w859586 _ hj) hsub] with m hm x hx
      have h1 : w435135 T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [w401600 i, one_mul] at h1
      show w435135 T m < (cd.w480404 m (Fin.castAdd k i) + cd.w735633 (Fin.castAdd k i) (cd.v602423 m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.v602423 m x).2 l).im
      rw [← cd.w038085 m (cd.v602423 m x) _, cd.w547990 w554030 m x]
      exact h1
  have w031407 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      w662836 (cd.w196953.w715144 S') (fun m y => w435135 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ w211692.GL.Loc T S
    · exact Or.inl ((w528198 _).1 hj)
    · right
      refine cd.w674189 ?_
      filter_upwards [w758804 (w859586 _ hj) hsub] with m hm x hx
      have h1 : w435135 T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show w435135 T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.v602423 m x) (Fin.natAdd n j)).im
      rw [cd.w547990 w554030 m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, w539995]
      exact h1
  refine ⟨S', cd.w196953, hsub, w529567, ?_, ?_⟩
  · exact {
      inj := fun m => cd.w120582 w554030 m _
      base := hbase
      w261823 := fun q => cd.w726383 w984677 h1b w932243 w310858 w414016 hq _ hbase w048022 w031407 δ w795580 _
      w206765 := fun q => cd.w674189 (cd.w242019 w857782 w554030 hsq S' w167635 _)
      w674636 := fun e => ⟨Fintype.equivFin (w700118 c c' w413139) (Sum.inl e), fun m x => by
        show cd.w605166 ((Fintype.equivFin (w700118 c c' cd.w413139)).symm
          (Fintype.equivFin (w700118 c c' cd.w413139) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      w281465 := fun m x _ => cd.w688875 w857782 m x
      w782393 := fun m x _ => cd.w547990 w554030 m x
      w298176 := fun e e' h => Sum.inl_injective (cd.w986635.injective h)
      w254282 := fun m x e => rfl
      w232487 := cd.w273156 w421401
      w689330 := fun m x => cd.w665237 _ hli w217862 w554030 hcomp m x
      w888895 := by
        show ℓ + Module.finrank ℚ (w211692.GL.Loc T S) = n + k
        rw [← w217862, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      w826657 := fun w269957 hκ hm => hκ (hcomp w269957 hm)
      w834649 := le_rfl
      w482009 := cd.w386143 w857782 S'
      h_bound := fun _ => cd.w215513 w857782
      encode := cd.w186178 w857782 w554030 hsq S' w167635
      w199536 := cd.w996626 w857782 _ hli w217862 w554030 hcomp w366788 S' }
  · unfold v514832.w758121
    exact ⟨rfl, fun l => cd.w986635 (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end w211692.w026710.w148827
