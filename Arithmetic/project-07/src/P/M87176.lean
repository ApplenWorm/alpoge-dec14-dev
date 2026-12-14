module
public import P.M86454
public import P.M76378
public import P.M02163
public import P.M76744

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma w278680 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma w340481 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma w614897 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma w514396 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma w944632 {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact w573381 ((smul_eq_zero.1 this).resolve_left hB)

private lemma w563493 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : w891620 X τ τ) :
    w891620 (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma w518893 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : w891620 X τ τ) :
    w891620 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma w590082 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : w698702 v x = 0) : v.valuation F x = 1 := by
  have w713276 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold w698702 at h
  rw [← WithZero.exp_log w713276, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma w080725 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem w314828 (hT : w434199) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (w632122 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w067073 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (w632122.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (w814025 : ∀ v, v ≠ 0 → ιM (X v) = w258430 0 p * w709496 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (w520342 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ w891620 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = w632122 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => w520342 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, w107972⟩ := w340481 hw'
  have w273846 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have w779677 : ∀ v, σ (Y v) = Y (w632122.mulVec v) := by
    intro v
    simp only [hY, ← w067073 v, w520342, w278680, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have w713276 : ∀ v, v ≠ 0 → w632122.mulVec v ≠ 0 := by
    intro v w573381 h
    have h1 := w067073 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact w573381 (he (by rw [h2, map_zero]))
  have w613992 : ∀ v, v ≠ 0 → v' (X (w632122.mulVec v) - X v ^ l) < 1 := by
    intro v w573381
    have w980250 : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v w573381).le (hint v w573381))
    have hL : w.valuation L (Y (w632122.mulVec v) - Y v ^ l) < 1 := by
      rw [← w779677 v]
      refine hσ _ ?_
      have h0 := w980250
      rw [w107972, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (w632122.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, w107972, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (w632122.mulVec v) - algebraMap L M (Y (w632122.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (w713276 v w573381)
    exact w614897 v' (w614897 v' h1 hM)
      (w514396 v' w980250 (hXY v w573381) l)
  have w809005 : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have w493342 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have w907695 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have w068587 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v w573381 =>
    w944632 (w907695 ▸ w493342) w573381
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have w675976 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases w779747 hT ιM p l hl w356582 w159769 w' w273846 τ₀ A hA w807303 0 X w814025 with h1 | h2
  ·
    have w167635 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        w632122.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (w632122.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact w614897 v' (w613992 a ha) h3
      rcases w809005 _ _ (w713276 a ha) (w068587 a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ w632122 B hp hμ w167635
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, w807303, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], w563493 w807303, ?_⟩
      rw [w675976, hMU, neg_one_mul]
  ·
    have w167635 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (w632122 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero w493342 ha
      have hc : v' (X (w632122.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        w614897 v' (w613992 _ (w068587 a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases w809005 _ _ (w713276 _ (w068587 a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (w632122 * B) _ hp hμ w167635
    have w651705 : w632122 = U * B.adjugate := by
      have h3 : (l : ZMod p) • w632122 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, w907695, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ w493342 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have w142861 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, w142861, w518893 w807303, by rw [hadj, w651705, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at w651705
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, w142861], w563493 (w518893 w807303), ?_⟩
      rw [w675976, hadj, w651705, neg_one_mul]

open Classical in
theorem w682750 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : w420111 W ≠ 0 ∧ w420111 W ≠ 1728 ∧ w698702 q (w420111 W) = 0 ∧ w698702 q (w420111 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (w632122 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w067073 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (w632122.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀) (j₀ : M)
    (w095346 : ιM j₀ = w949631 τ₀) (w337904 : w'.valuation M (algebraMap L M (algebraMap K L (w420111 W)) - j₀) < 1)
    (w159470 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = w258430 k p * w709496 k p v τ₀ ∧
      w'.valuation M (algebraMap L M (w520342 k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ w891620 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = w632122 := by
  have w122007 : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (w159470 0 v h) with hX
  have w814025 : ∀ v, v ≠ 0 → ιM (X v) = w258430 0 p * w709496 0 p v τ₀ := fun v w573381 => by
    simp only [hX, w573381, dite_false]
    exact (Classical.choose_spec (w159470 0 v w573381)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (w520342 0 p W (e v)) - X v) < 1 := fun v w573381 => by
    simp only [hX, w573381, dite_false]
    exact (Classical.choose_spec (w159470 0 v w573381)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := w340481 hw
  obtain ⟨n₂, hn₂, hval₂⟩ := w340481 hw'
  have hunit : ∀ x : K, x ≠ 0 → w698702 q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, w590082 hx h, one_pow, one_pow]
  have w259817 : w'.valuation M j₀ = 1 :=
    w080725 _ (hunit _ hj.1 hj.2.2.1) w337904
  have w725855 : w'.valuation M (j₀ - 1728) = 1 := by
    refine w080725 _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using w337904
  have w273846 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 w159769)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have w911673 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have w258551 : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro w911673
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' w911673
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ w273846) (Ideal.mul_mem_right _ _ w911673)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact w314828 hT p w122007 W e he.1 l hl w356582 w159769 ιM q hq w hw w' hw' σ hσ w632122 w067073
    τ₀ A hA w807303 X w814025 hXY
    (fun v w573381 => w499350 hT ιM p w' hl τ₀ A hA w807303 0 v w573381 (X v) (w814025 v w573381))
    (fun a b ha hb hab hab' =>
      w214912 hT ιM p w122007 w' w258551 τ₀ j₀ w095346 w259817 w725855 X w814025 a b ha hb hab hab')

end w387988
