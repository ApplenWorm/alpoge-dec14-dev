module
public import P.M48164
public import P.M46911
public import P.M30227
public import P.M94734
public import P.M14974
public import P.M15416
public import P.M89781
public import P.M00188
public import P.M65838
public import P.M16153

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w983046
open w883580 w357961 w357961.w080701 w903466 v767560

variable {w : w883580.w178017} {sc : w816080}

private theorem w572884 {X : Type} [MetricSpace X] [w903466 X] (a b : X) : w225675 a ≤ w225675 b + dist a b := by
  unfold w225675
  linarith [dist_triangle a b 0]

private theorem w823686 (w : w883580.w178017) (ω : v052466) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.w953472 ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.w420401 P v) (w.A.w420401 P p ⊞₂ w.A.w420401 P u) ≤ 9 * δ := by
  have hm := w280452 w.A
  have w221876 : 0 ≤ R := hp.range.v827238 hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, w892596⟩ :=
    w.w063073 (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have w508645 := w560912.w869930 hm y' p
  have w917482 := w560912.w869930 hm z' u
  rw [hp.mean, sub_zero] at w508645
  rw [hu.mean, sub_zero] at w917482
  have w850081 : |(y' ⊞₂ z').v463997| ≤ 4 * δ := by
    rw [w560912.w115079]
    have := abs_add_le y'.v463997 z'.v463997
    linarith
  have hc := v155653.w979750 (y' ⊞₂ z')
  have w917417 := w903466.w933315 y' z' p u
  refine ⟨(y' ⊞₂ z').w219048, ?_, ?_, ?_⟩
  · refine (IsRat.w219048 w.w727006 hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').w219048 (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine v052466.w953472.mono ω (w892596 ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have w860464 : dist (w.A.w420401 P (y' ⊞₂ z')) (w.A.w420401 P y' ⊞₂ w.A.w420401 P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.w420401 P (y' ⊞₂ z')) (y := w.A.w420401 P y' ⊞₂ w.A.w420401 P z')]
    have r1 := w586893 P (y' ⊞₂ z').w219048 (y' ⊞₂ z')
    have r2 := w586893 P y' p
    have w080042 := w586893 P z' u
    have w773159 := w903466.w933315 (w.A.w420401 P y') (w.A.w420401 P z') (w.A.w420401 P p) (w.A.w420401 P u)
    linarith [dist_triangle4 (w.A.w420401 P (y' ⊞₂ z').w219048) (w.A.w420401 P (y' ⊞₂ z'))
      (w.A.w420401 P y' ⊞₂ w.A.w420401 P z') (w.A.w420401 P p ⊞₂ w.A.w420401 P u)]

private theorem w075387 (w : w883580.w178017) (ω : v052466) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (w080701.w502595 u j) ≤ j * (8 * δ) ∧
      ω.w953472 (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.w420401 P p) (w080701.w502595 (fun i => w.A.w420401 P (u i)) j) ≤ j * (9 * δ) := by
  have hm := w280452 w.A
  have w522544 : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.v665726 w.w727006
    · simp [w080701.w502595]
    · simpa [w080701.w502595] using
        v052466.w064037 ω (Q := fun P => dist (w.A.w420401 P 0) 0 ≤ 0) fun P _ => w492669 P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have w525050 : j < N := by omega
    have w221876 : 0 ≤ R := (hu j w525050).range.v827238 hm
    have w839343 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast w525050
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, w573381, w624778, hvm⟩ := w823686 w ω hp (hu j w525050) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have w152520 : 0 ≤ H := by positivity
    have w007448 : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.w077387
    refine ⟨v, w573381.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : w080701.w502595 u (j + 1) = w080701.w502595 u j ⊞₂ u j := rfl
      rw [e]
      have := w903466.w933315 p (u j) (w080701.w502595 u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (w080701.w502595 u j ⊞₂ u j)]
    · have w800729 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have w831995 : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right w800729 w007448.le
      refine v052466.w953472.mono ω (v052466.w953472.v873474 ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : w080701.w502595 (fun i => w.A.w420401 P (u i)) (j + 1)  =
          w080701.w502595 (fun i => w.A.w420401 P (u i)) j ⊞₂ w.A.w420401 P (u j) := rfl
      rw [e]
      have := w903466.w933315 (w.A.w420401 P p) (w.A.w420401 P (u j)) (w080701.w502595 (fun i => w.A.w420401 P (u i)) j)
        (w.A.w420401 P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.w420401 P v) (w.A.w420401 P p ⊞₂ w.A.w420401 P (u j))
        (w080701.w502595 (fun i => w.A.w420401 P (u i)) j ⊞₂ w.A.w420401 P (u j))]

private theorem w717680 (w : w883580.w178017) (ω : v052466) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.w953472 (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      w225675 (w114542 (fun i => w.A.w420401 P (u i)) N) ≤ w225675 (w114542 u N) + 17 * δ := by
  obtain ⟨p, -, hpd, w527694⟩ := w075387 w ω hu hδ hS N le_rfl
  refine v052466.w953472.mono ω w527694 le_rfl ?_
  rintro P - h
  have w271105 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : w225675 (w114542 (fun i => w.A.w420401 P (u i)) N) =
      (N : ℝ)⁻¹ * w225675 (w080701.w502595 (fun i => w.A.w420401 P (u i)) N) := by
    unfold w114542; rw [w889675]; simp
  have e2 : w225675 (w114542 u N) = (N : ℝ)⁻¹ * w225675 (w080701.w502595 u N) := by
    unfold w114542; rw [w889675]; simp
  have a1 := w572884 (w080701.w502595 (fun i => w.A.w420401 P (u i)) N) (w.A.w420401 P p)
  have a2 := w572884 p (w080701.w502595 u N)
  rw [(w194888 P p).2] at a1
  rw [dist_comm] at a1
  have hb : w225675 (w080701.w502595 (fun i => w.A.w420401 P (u i)) N) ≤ w225675 (w080701.w502595 u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 w271105.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ w271105.ne', one_mul] at this
  exact this

private theorem w235487 (w : w883580.w178017) (ω : v052466) {v : w.A.M.F} {R B : ℝ} (w573381 : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (w114542 u N) (w962033 v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.w953472 σ fun P => dist (w114542 (fun i => w.A.w420401 P (u i)) N) (w962033 (w.A.w420401 P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : w131897 → ℕ := fun _ => 0 with w675658
  have w512847 : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have w867565 : w225675 v ≤ R := (w573381.range.w847700 (w280452 _)).1
  have w221876 : 0 ≤ R := w573381.range.v827238 (w280452 _)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.w933342 w512847 v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.w933342 w512847 (w.A.w420401 P v) hε2)).exists
  have : Finite (Lift.w790105 Z I) := Lift.w107745 Z I
  let : Fintype (Lift.w790105 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.w790105 Z I) → ℝ := fun θ =>
    dist (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.w790105 Z I) → ℝ := fun P θ =>
    dist (w080701.w114542 (Lift.w341542 θ (w.A.w420401 P v)) N) (Lift.w123375 (Lift.w790105 Z I) (w.A.w420401 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.w791886 _ w867565 hN
  have w188036 : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.w791886 _ (by rw [(w194888 P v).2]; exact w867565) hN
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
  have w266954 : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.w341542 θ v i) R B := fun i hi => by
    unfold Lift.w341542
    simp only [hi, ↓reduceDIte]
    exact w573381.g w.w727006 _
  have hpr : ∀ u : w.A.M.F, w831599 Z u = w962033 u := fun u => w487753 0 u
  have w713911 : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, w831599 Z u = w962033 u := fun P u => w487753 0 u
  refine ⟨Lift.w341542 θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt w128625.le]; ring
    have h₁ : dist (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (w080701.w114542 (Lift.w341542 θ v) N) (Lift.w123375 (Lift.w790105 Z I) v) (w962033 v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with w467053
    have w086511 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos w086511 (by positivity)
    have hMk := w943466 ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have w795788 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, w467053, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine v052466.w953472.mono ω hMk w795788 fun P hP hQ => ?_
    have e : (fun i => w.A.w420401 P (Lift.w341542 θ v i)) = Lift.w341542 θ (w.A.w420401 P v) :=
      funext fun i => Lift.w298275 P θ v i
    rw [e]
    have w654005 : 0 ≤ (N : ℝ) * σ := mul_nonneg w128625.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt w654005]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (w080701.w114542 (Lift.w341542 θ (w.A.w420401 P v)) N)
        (Lift.w123375 (Lift.w790105 Z I) (w.A.w420401 P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [w713911 P] at h₆
    linarith [dist_triangle (w080701.w114542 (Lift.w341542 θ (w.A.w420401 P v)) N)
      (Lift.w123375 (Lift.w790105 Z I) (w.A.w420401 P v)) (w962033 (w.A.w420401 P v))]

theorem w422603 (hT : w648824.w841544 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X) {x : w.A.M.F}
    (hx0 : x.v463997 = 0) (w912682 : v050344 X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.v090508 x sc.G sc.G o) :
    sc.ω.w953472 (w648824.v670591 sc 1) fun P => w225675 (w962033 (w.A.w420401 P x)) ≤ 4 * o + w648824.v670591 sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, w800729, w387345⟩ := w920300.w950352.w095949 hT
  set ε := w648824.v670591 sc 1 with w998105
  set δ := ε / 100 with w285423
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with w070265
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have w116903 : 0 ≤ o := dist_nonneg.trans hyx
  have w059461 : w225675 (w962033 x) ≤ 0 := by
    have := v155653.w188791 x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : w225675 (w962033 y) ≤ o := by
    have := w849039.w188791 y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := w235487 w sc.ω hy hN hε0 hδ
  have w418967 := w717680 w sc.ω hN hu hδ le_rfl
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hum w418967) w800729 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := w849039.w188791 (w.A.w420401 P x) (w.A.w420401 P y)
  have a2 := w586893 P x y
  have a3 := w572884 (w962033 (w.A.w420401 P y)) (w114542 (fun i => w.A.w420401 P (u i)) N)
  have w560602 := w572884 (w114542 u N) (w962033 y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end w920300.v359527.w983046
