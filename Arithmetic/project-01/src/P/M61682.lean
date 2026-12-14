module
public import P.M36717

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w703637
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem w688505 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    w915798 v x hx = 0 ↔ v x < 1 := by
  rw [w915798, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra w687479 F] {g : ℕ}

theorem w963764 (w768197 : w135282) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : w012146 v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D w687479 F u = ∑ j, a j • KaehlerDifferential.D w687479 F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : w012146 v (Function.update T i u) := by
  classical
  have w814235 : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have w883389 := w768197 w687479 F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent w687479 (Function.update T i u) := by
      rw [(w883389 (Function.update T i u)).2.1]
      have w908846 : ∀ j, KaehlerDifferential.D w687479 F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D w687479 F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(w883389 T).1 1 _ _ w908846, one_mul]
      have w557112 : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [w557112]
      have h1 : v489398 w687479 (1 : F) T ≠ 0 := (w883389 T).2.1.1 hT.basis.1
      have e : v489398 w687479 (a i) T = a i • v489398 w687479 1 T := by simp [v489398, smul_smul]
      rw [e]
      exact smul_ne_zero w814235 h1
    exact ((w883389 T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, w641150⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have w521748 : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using w521748
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' w521748 (ha j)
    · have w500772 : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D w687479 F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D w687479 F (T j)) i
            ((b i / a i) • KaehlerDifferential.D w687479 F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => w500772 j, Finset.sum_update_of_mem (Finset.mem_univ i), w641150, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ w814235, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem w221606 (hA : w308735) (hB : w351438) (hC : w798147) : w746670 := by
  intro w768197 w095606 F _ _ s v g T u hT hu w462571
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, w963764 w768197 hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, w432260, hDf⟩ := hC w768197 F s v g T hT.frame hT.place
  have w710571 : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : w687479)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : w507421 v) = 0 := by
    have e : ((s.p : ℕ) : w507421 v) = w915798 v (s.p : F) w710571.le := by
      rw [w915798, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, w688505]
    exact w710571
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (w507421 v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (w507421 v) s.p g (fun i => w915798 v (T i) (hT.frame.mem i)) D w432260
    (hB w095606 F s v g T hT) (w915798 v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((w688505 v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : w915798 v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [w915798, hs, map_sub, map_pow, hy, w915798, sub_self]
  exact absurd ((w688505 v _ h1).1 e) (not_lt.2 (w462571 t))

end w439130.w611278.Dual.w703637
