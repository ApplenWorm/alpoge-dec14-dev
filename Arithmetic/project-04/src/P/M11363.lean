import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w763120

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w034423 {σ : Type} (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w932599 {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    v992012 g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 c h

theorem w953874 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 h

theorem w107786 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem w108574 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w968506 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  unfold w854558 w536890 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w590140 {n r : ℕ} (F : w523590 n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.w889322 s e) :
    F.w889322 s' e := by
  unfold w523590.w889322 at *
  exact ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

theorem w462990 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : w374723.w678714 g z) : w374723.w678714 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => w968506 h (hw l), hg⟩

theorem w363277 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : v452669 s τ O) : v452669 s' τ O := by
  unfold v452669 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => w968506 h (hs i), hu⟩

theorem w588101 {n : ℕ} (F : w523590 n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.w948751 s b S) : F.w948751 s' b S := by
  unfold w523590.w948751 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, w363277 h hO, w968506 h hl, hbl, hS⟩

theorem w466675 {n : ℕ} (F : w523590 n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ w854558 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have w551961 : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact w586498 (by norm_num)
          (w107786 (w107786 (w034423 _) (w953874 (w034423 _))) (w932599 (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact w586498 (by norm_num) (w107786 (w034423 _) (w953874 (w034423 _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have w573381 : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ w573381, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero w551961)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact w586498 (by norm_num)
          (w107786 (w107786 (w108574 (w034423 _) (w034423 _)) (w586498 (by norm_num) (w953874 (w034423 _))))
            (w932599 (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem w769344 {n : ℕ} (F : w523590 n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    w927390 F.D u = ∏ i, d i / u i := by
  unfold w927390
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem v317341 {n : ℕ} (F : w523590 n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.w889322 s u ∧ (∀ i, O.valuation (u i) = 1) ∧ w927390 F.D u ≠ 0 ∧
      F.w071360 O (2 * n) (w927390 F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using w466675 F O
  have hlv := w769344 F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => w968506 h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem w689556 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (w237831 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have w832663 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have w401770 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have w653026 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [w832663, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [w832663]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, w237831, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, w653026, mul_ne_zero (pow_ne_zero _ w401770) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem w500563 {n : ℕ} (F : w523590 n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.w071360 O e x⁻¹) :
    F.w071360 O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end w763120

open w763120 in
theorem w763120 : w287199 := by
  intro G G' w513829 hR s n L m r X t b O w217862 ht w068228 hms hb hO
  have hG := w513829.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.w519721 (by have := hG.w877084 99 s; omega)).trans (by simpa using w513829.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := w217862.2.1.trans (hG.w016201 1 s)
  have key : ∀ k ≤ L, X.w678504 O L m b ∨ X.w948751 (G' s) b {f | X.w455119 t m f} ∨
      ∃ u : Fin n → X.K, X.w889322 (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * w927390 X.D u ≠ 0 ∧
          X.w071360 O (2 * n) (π ^ k * w927390 X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := v317341 X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, w237831, w452736, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.w016201 (k + 1) s
      have hu0 : w927390 X.D u ≠ 0 := right_ne_zero_of_mul w452736
      rcases hR (G^[k + 1] s) n m r X t b O u (w462990 hsk w217862) (w590140 X hsk ht)
          (hms.trans hsk) (w968506 hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', w257856, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have w343311 : w927390 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := w689556 w237831 w452736 w343311 hlt
        refine Or.inr (Or.inr ⟨u', ?_, w257856, π', h1, h2, w500563 X w452736 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (w588101 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, w237831, w452736, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, w237831, w452736, hP⟩⟩

end w439130.w705092.Cone
