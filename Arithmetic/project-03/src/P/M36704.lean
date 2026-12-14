module

public import P.M65650

public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem w649057 {R R' : Subalgebra L K} (hfg : R'.FG) (hK : IsFractionRing R K) :
    ∃ h : R, h ≠ 0 ∧ ∀ a ∈ R', ∃ (k : ℕ) (r : R), a * (h : K) ^ k = r := by
  classical
  obtain ⟨t, ht⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) t
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  intro a ha
  rw [← ht] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := hb x hx
    refine ⟨1, r, ?_⟩
    rw [pow_one, mul_comm]
    rw [Algebra.smul_def] at hr
    exact hr.symm
  | algebraMap c => exact ⟨0, algebraMap L R c, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, r, hr⟩ := hx
    obtain ⟨l, r', hr'⟩ := hy
    refine ⟨k + l, r * (b : R) ^ l + r' * (b : R) ^ k, ?_⟩
    push_cast
    rw [← hr, ← hr']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨k, r, hr⟩ := hx
    obtain ⟨l, r', hr'⟩ := hy
    refine ⟨k + l, r * r', ?_⟩
    push_cast
    rw [← hr, ← hr']
    ring

private theorem w887086 {g : ℕ} {R : Subalgebra L K} (x : Fin g → R)
    (hx : IsTranscendenceBasis L fun j => (x j : K)) (h : R) (hh : h ≠ 0) :
    ∃ (b : MvPolynomial (Fin g) L) (c : R), b ≠ 0 ∧ h * c = aeval x b := by
  classical
  set A := Algebra.adjoin L (Set.range fun j => (x j : K))
  have halg : IsAlgebraic A (h : K) := hx.isAlgebraic.isAlgebraic _
  have w382148 : (h : K) ≠ 0 := fun h0 => hh (Subtype.ext h0)
  obtain ⟨q, w190203, hq⟩ :=
    halg.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero w382148)
  have w180920 : A ≤ R := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (x j).2)
  let ι : A →+* R := (Subalgebra.inclusion w180920).toRingHom
  have hcomp : (R.val : R →+* K).comp ι = algebraMap A K := by
    ext a
    rfl
  have w000881 : (q.map ι).eval h = 0 := by
    apply Subtype.val_injective
    have e := Polynomial.hom_eval₂ q ι (R.val : R →+* K) h
    rw [Polynomial.eval_map]
    change (R.val : R →+* K) (Polynomial.eval₂ ι h q) = 0
    rw [e, hcomp]
    exact hq
  have hdvd : h ∣ ι (q.coeff 0) := by
    have d := map_dvd (Polynomial.evalRingHom h) (Polynomial.X_dvd_sub_C (p := q.map ι))
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C, w000881,
      Polynomial.coeff_map, zero_sub, dvd_neg] at d
    exact d
  obtain ⟨c, hc⟩ := hdvd
  have hmem : ((q.coeff 0 : A) : K) ∈
      (aeval fun j => (x j : K) : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact (q.coeff 0).2
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, c, ?_, ?_⟩
  · rintro rfl
    apply w190203
    apply Subtype.val_injective
    rw [← hb, map_zero]
    rfl
  · apply Subtype.val_injective
    rw [← hc]
    change ((q.coeff 0 : A) : K) = R.val (aeval x b)
    rw [MvPolynomial.comp_aeval_apply]
    exact hb.symm

private theorem w306758 {g : ℕ} {R : Subalgebra L K} (x : Fin g → R)
    (b : MvPolynomial (Fin g) L) (φ : R →+* ℂ) (s : L →+* ℂ) (hs : φ.comp (algebraMap L R) = s)
    (z : Fin g → ℂ) (hz : ∀ j, φ (x j) = z j) : φ (aeval x b) = eval z (map s b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map, hs]
  congr 1
  funext j
  exact hz j

private theorem w277584 {R R' : Subalgebra L K} (hle : R ≤ R') (h : R) (φ : R →+* ℂ)
    (hφ : φ h ≠ 0) (ψ : R' →+* ℂ) (hψ : ψ.comp (Subalgebra.inclusion hle).toRingHom = φ) (a : R')
    (k : ℕ) (r : R) (w870350 : (a : K) * (h : K) ^ k = r) : ψ a = φ r / φ h ^ k := by
  have e : a * (Subalgebra.inclusion hle h) ^ k = Subalgebra.inclusion hle r := by
    apply Subtype.val_injective
    simpa using w870350
  have e2 := congrArg ψ e
  rw [map_mul, map_pow] at e2
  have w555506 : ψ (Subalgebra.inclusion hle h) = φ h := by rw [← hψ]; rfl
  have w183767 : ψ (Subalgebra.inclusion hle r) = φ r := by rw [← hψ]; rfl
  rw [w555506, w183767] at e2
  rw [eq_div_iff (pow_ne_zero _ hφ)]
  exact e2

private theorem v230108 {R R' : Subalgebra L K} (hle : R ≤ R') (h : R)
    (hrep : ∀ a : R', ∃ (k : ℕ) (r : R), (a : K) * (h : K) ^ k = r) (φ : R →+* ℂ) (hφ : φ h ≠ 0) :
    ∃ ψ : R' →+* ℂ, ψ.comp (Subalgebra.inclusion hle).toRingHom = φ := by
  choose k r w370123 using hrep
  have wd : ∀ (a : R') (l : ℕ) (t : R), (a : K) * (h : K) ^ l = t →
      φ (r a) / φ h ^ k a = φ t / φ h ^ l := by
    intro a l t hat
    have e : r a * h ^ l = t * h ^ k a := by
      apply Subtype.val_injective
      push_cast
      rw [← w370123 a, ← hat]
      ring
    have e2 := congrArg φ e
    simp only [map_mul, map_pow] at e2
    rw [div_eq_div_iff (pow_ne_zero _ hφ) (pow_ne_zero _ hφ)]
    exact e2
  refine ⟨⟨⟨⟨fun a => φ (r a) / φ h ^ k a, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [wd 1 0 1 (by simp)]
    simp
  · intro a b
    have hab : ((a * b : R') : K) * (h : K) ^ (k a + k b) = ((r a * r b : R) : K) := by
      push_cast
      rw [← w370123 a, ← w370123 b]
      ring
    dsimp only
    rw [wd (a * b) (k a + k b) (r a * r b) hab, map_mul, pow_add, div_mul_div_comm]
  · dsimp only
    rw [wd 0 0 0 (by simp)]
    simp
  · intro a b
    have hab : ((a + b : R') : K) * (h : K) ^ (k a + k b) =
        ((r a * h ^ k b + r b * h ^ k a : R) : K) := by
      push_cast
      rw [← w370123 a, ← w370123 b]
      ring
    dsimp only
    rw [wd (a + b) (k a + k b) (r a * h ^ k b + r b * h ^ k a) hab]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    have h1 : φ h ^ k a ≠ 0 := pow_ne_zero _ hφ
    have h2 : φ h ^ k b ≠ 0 := pow_ne_zero _ hφ
    field_simp
  · ext x
    change φ (r (Subalgebra.inclusion hle x)) / φ h ^ k (Subalgebra.inclusion hle x) = φ x
    rw [wd (Subalgebra.inclusion hle x) 0 x (by simp)]
    simp

private theorem w170780 {R R' : Subalgebra L K} (hle : R ≤ R') (h : R)
    (hrep : ∀ a : R', ∃ (k : ℕ) (r : R), (a : K) * (h : K) ^ k = r) (φ : R →+* ℂ) (hφ : φ h ≠ 0)
    (ψ₁ ψ₂ : R' →+* ℂ) (h₁ : ψ₁.comp (Subalgebra.inclusion hle).toRingHom = φ)
    (h₂ : ψ₂.comp (Subalgebra.inclusion hle).toRingHom = φ) : ψ₁ = ψ₂ := by
  ext a
  obtain ⟨k, r, w370123⟩ := hrep a
  rw [w277584 hle h φ hφ ψ₁ h₁ a k r w370123, w277584 hle h φ hφ ψ₂ h₂ a k r w370123]

theorem w539959 : w895359 := by
  intro w532567 g L K _ _ _ m m' hle w721131 hcoeff s
  classical
  obtain ⟨h, w767044, hrep⟩ := w649057 (R := m.ring) m'.w045900 m.isFractionRing
  obtain ⟨b, c, w055743, hbc⟩ := w887086 m.coord m.isTranscendenceBasis h w767044
  have hΔ : map s b ≠ 0 := fun h0 =>
    w055743 (MvPolynomial.map_injective s s.injective (by rw [h0, map_zero]))
  have hae : ∀ᵐ z : Fin g → ℂ, eval z (map s b) ≠ 0 := by
    rw [ae_iff]
    simpa using w532567 g (map s b) hΔ
  have w534835 : ∀ a : m'.ring, ∃ (k : ℕ) (r : m.ring), (a : K) * (h : K) ^ k = r :=
    fun a => hrep a a.2
  let ι : m.ring →+* m'.ring := (Subalgebra.inclusion hle).toRingHom
  have w169984 : ∀ j, ι (m.coord j) = m'.coord j := fun j => Subtype.ext (w721131 j)
  have w006292 : ι m.coeff = m'.coeff := Subtype.ext hcoeff
  have w894928 : ι.comp (algebraMap L m.ring) = algebraMap L m'.ring := by
    ext c
    exact congrArg Subtype.val ((Subalgebra.inclusion hle).commutes c)
  unfold w219925.w484065
  refine lintegral_congr_ae (hae.mono fun z hz => ?_)
  dsimp only
  have w713276 : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap L m.ring) = s → (∀ j, φ (m.coord j) = z j) →
      φ h ≠ 0 := by
    intro φ w398641 w836293 h0
    apply hz
    rw [← w306758 m.coord b φ s w398641 z w836293, ← hbc, map_mul, h0, zero_mul]
  let e : {φ' : m'.ring →+* ℂ // φ'.comp (algebraMap L m'.ring) = s ∧ ∀ j, φ' (m'.coord j) = z j} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
    fun φ' => ⟨φ'.1.comp ι, by rw [RingHom.comp_assoc, w894928]; exact φ'.2.1,
      fun j => by rw [RingHom.comp_apply, w169984]; exact φ'.2.2 j⟩
  have he : Function.Bijective e := by
    constructor
    · intro φ₁ φ₂ h12
      have w683721 : φ₂.1.comp ι = φ₁.1.comp ι := (congrArg Subtype.val h12).symm
      exact Subtype.ext (w170780 hle h w534835 (φ₁.1.comp ι) (w713276 _ (e φ₁).2.1 (e φ₁).2.2)
        φ₁.1 φ₂.1 rfl w683721)
    · intro φ
      obtain ⟨ψ, hψ⟩ := v230108 hle h w534835 φ.1 (w713276 φ.1 φ.2.1 φ.2.2)
      refine ⟨⟨ψ, ?_, fun j => ?_⟩, Subtype.ext hψ⟩
      · rw [← w894928, ← RingHom.comp_assoc]
        rw [show ψ.comp ι = φ.1 from hψ]
        exact φ.2.1
      · rw [← w169984 j, ← RingHom.comp_apply]
        rw [show ψ.comp ι = φ.1 from hψ]
        exact φ.2.2 j
  rw [← (Equiv.ofBijective e he).tsum_eq]
  refine tsum_congr fun φ' => ?_
  change (‖(φ'.1.comp ι) m.coeff‖₊ : ENNReal) ^ 2 = (‖φ'.1 m'.coeff‖₊ : ENNReal) ^ 2
  rw [RingHom.comp_apply, w006292]

end w439130.w611278
