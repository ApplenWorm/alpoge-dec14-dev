import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w776089

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w968506 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  unfold w854558 w536890 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w590140 {d : ℕ} (X : w931289 d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.w889322 s e) :
    X.w889322 s' e := by
  unfold w931289.w889322 at *
  exact ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

theorem w363277 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : v452669 s τ O) : v452669 s' τ O := by
  unfold v452669 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => w968506 h (hs i), hu⟩

theorem w588101 {d : ℕ} (X : w931289 d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.w948751 s b S) : X.w948751 s' b S := by
  unfold w931289.w948751 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, w363277 h hO, w968506 h hl, hbl, hS⟩

theorem w856559 {d : ℕ} (X : w931289 d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem w804391 {d : ℕ} (X : w931289 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem w988878 {d : ℕ} (X : w931289 d) {O : ValuationSubring X.K} (hO : X.w767388 O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold w931289.w767388 at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply w856559 X i
    simp [w931289.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem w854196 {d : ℕ} (X : w931289 d) (i : Fin X.n) : w854558 2 X.τ (X.τ i) := by
  unfold w854558 w536890
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (w951798 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (w951798 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (w951798 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem w396702 {d s : ℕ} (X : w931289 d) (hy : X.w889322 s X.y) : X.w889322 s X.τ := by
  unfold w931289.w889322 at *
  exact ⟨(w804391 X).trans hy.1, fun i => w968506 (by omega) (w854196 X i)⟩

theorem w228670 {d : ℕ} (X : w931289 d) : w927390 X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold w927390
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem w912335 {d : ℕ} (X : w931289 d) {O : ValuationSubring X.K} (hO : X.w767388 O) :
    O.valuation (w927390 X.D X.τ) = 1 := by
  rw [w228670, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, w988878 X hO i, inv_one]

theorem w689556 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (w452736 : π ≠ 0)
    (w237831 : O.valuation π ≤ 1) (w381439 : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have w832663 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have w401770 : ρ ≠ 0 := div_ne_zero ha ha'
  have w653026 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [w832663, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [w832663, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, w401770, w653026.le, w653026, ?_⟩
    have w462571 : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, w452736, w237831, w381439 (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end w776089

open w776089 in
theorem w776089 : w074221 := by
  intro G G' w513829 hR s d L m X b O hy hL w068228 hms hb hO
  have hG := w513829.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.w324033 hk le_rfl).trans ((hG.w519721 (w068228.trans (hG.w016201 99 s))).trans
      (by simpa using w513829.2 s))
  have key : ∀ k ≤ L, X.w678504 O L m b ∨ X.w948751 (G' s) b {f | X.w232148 m f} ∨
      ∃ u : Fin X.n → X.K, X.w889322 (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        w927390 X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * w927390 X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have w573381 := w912335 X hO
      refine Or.inr (Or.inr ⟨X.τ, w396702 X hy, w988878 X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, w573381]⟩)
      intro h
      rw [h, map_zero] at w573381
      exact zero_ne_one w573381
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, w452736, w237831, w381439, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.w016201 k s
      rcases hR (G^[k] s) d m X b O u (w590140 X hsk hy) (hms.trans hsk) (w968506 hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', w257856, hlt⟩ | hsep
      · left
        unfold w931289.w678504
        exact ⟨u, hu1, Or.inl hle⟩
      · have w343311 : w927390 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := w689556 w452736 w237831 w381439 hπ w343311 hlt
        refine Or.inr (Or.inr ⟨u', ?_, w257856, w343311, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (w588101 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, w452736, -, w381439, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold w931289.w678504
    exact ⟨u, hu1, Or.inr ⟨π, w452736, w381439 hL, hπ⟩⟩

end w439130.w705092.w374723
