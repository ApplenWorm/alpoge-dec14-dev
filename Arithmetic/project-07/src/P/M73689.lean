module
public import P.M88599
public import P.M73365
import P.M89144
import P.M61091
import P.M29589
import P.M94054
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def w518610 {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma w788118 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (w518610 E y) = w518610 E (f ∘ y) := by
  simp [w518610, map_prod, map_sub, map_sum, map_mul]

private lemma w530912 {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : w518610 E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    w518610 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [w788118, MvPolynomial.map_map, e, h]

private lemma w725801 {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : w518610 E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let w011638 : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let w763547 : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C w011638 (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C w011638) =
      (MvPolynomial.eval₂Hom Polynomial.C w763547).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [w011638, w763547]
    | some b => by_cases hb : b = a <;> simp [w011638, w763547, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [w518610, map_prod, w763547, ite_mul, Finset.sum_ite_eq']
  have w295639 : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR w295639, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def w137196 {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma w101661 {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (w137196 v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ w137196 v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma w957890 {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (w095346 : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : w518610 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : w518610 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let w573916 : A →+* O := φ.codRestrict O hφ
  have w720060 : ∀ c, (w573916 c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom w573916 ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [w720060]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      w518610 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := w725801 (R := O) Subtype.val_injective w573916 ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom w573916 ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ w095346 y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      w518610 E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        w518610 E Y = MvPolynomial.map (Polynomial.eval₂RingHom w573916 ⟨j, hj⟩) H :=
    fun j hj Y h => w530912 O.subtype Subtype.val_injective w573916 ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp w573916) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [w720060]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ w095346 Y₀ h₀
  have := w101661 v
  let red := Ideal.Quotient.mk (w137196 v)
  have w418967 : red.comp (Polynomial.eval₂RingHom w573916 ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom w573916 ⟨j₀, w095346⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ w137196 v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let w820043 := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have w960514 : ∀ Y : ι → O, w820043 (w518610 E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [w820043, σ, w518610, map_prod]
  have hz₁ : w820043 (w518610 E Y₁) = 0 := by
    rw [w960514]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : w820043 (w518610 E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [w820043, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, w418967]
  rw [w960514, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ w137196 v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def w534452 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w588895 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w985199 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : w262961 w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma w539093 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ w698702 v x ↔ v.valuation F x ≤ 1 := by
  unfold w698702
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma w431697 {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma w879243 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (w626395 : w698702 v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have w911673 : v.valuation F (6 * p : F) = 1 := by
    have w713276 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold w698702 at w626395
    rw [← WithZero.exp_log w713276, neg_eq_zero.1 w626395, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast w431697 (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast w431697 (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, w911673] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', w911673, one_mul]

private lemma w011581 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < w698702 v x := by
  have w713276 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold w698702
  rw [neg_pos, WithZero.log_lt_iff_lt_exp w713276, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w095096
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w725057 : w871048) (w513829 : w207341) (w146387 : w670075)
    (w403273 : w356851)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (w420111 W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (w855606 : w026095 ι w K hK v') (w014942 : w128397 K p c) :
    ∃ g : SL(2, ℤ), w565782 ι w p (w944130 c) P.τ (w130661 c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w875038 : w949631 (w130661 c) = c := by
    rcases hc with rfl | rfl
    · have e : w130661 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [w130661, UpperHalfPlane.ρ]) (by simp [w130661, UpperHalfPlane.ρ]))
      rw [e, w002640, Nat.cast_zero]
    · have e : w130661 1728 = UpperHalfPlane.I := by simp [w130661]
      rw [e, w308344, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have w610478 : w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
    rw [w432647 w513829 _ w870431 Λ hΛ P.τ hτ]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := w944130 c with hk
  set τ₀ := w130661 c with w242663
  set m : ℕ := w258430 k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, w258430, hp0]
  have w263956 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [w855606 x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((w539093 x).2 hx))
  have w895501 : v' (m : K) = 1 := by
    have w874352 : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, w258430, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, w985199 hwv, map_pow, w879243 hp0 w626395, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have w984942 : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at w874352
      exact zero_ne_one w874352
    rw [e, w855606 _ w984942]
    simp [w698702, w874352]
  let := w534452 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * w709496 k p b τ with w943557
  have w354342 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧ w935909 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := w445303 k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * w709496 k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, w588895 g hb, ↓reduceIte]
      rw [w144036 k p g b τ]
  obtain ⟨H, hH⟩ := w350212 (w012249 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos w354342 hinv
  obtain ⟨E, w109029, w400209, w837062⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        w518610 E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (w012249 p).subtype (w949631 τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have w180920 : w012249 p ≤ R₀ := by
    rw [w012249, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have w462571 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one w462571
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have w159931 : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have w495637 : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (w159931.mem_of_integral w495637) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, w263956 x hx⟩
  let φK : w012249 p →+* K :=
    (w012249 p).subtype.codRestrict K fun a => (hRK _ (w180920 a.2)).1
  have w285175 : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (w180920 a.2)).2
  have w765285 : K.subtype.comp φK = (w012249 p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (w420111 W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have w173450 : v.valuation F (w420111 W) ≤ 1 := by
    have e : w420111 W = (w420111 W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (w431697 c))
  have hj₁ : v' j₁ ≤ 1 := w263956 _ (by rw [w985199 hwv]; exact pow_le_one' w173450 _)
  have w095346 : v' j₀ ≤ 1 := w263956 _ (by
    have h := w431697 (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, w985199 hwv]
    exact pow_le_one' h _)
  have w080892 : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (w420111 W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : w420111 W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (w420111 W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [w855606 _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [w835629 hwv]
      have he : 0 < w191320 (F := F) w := by
        unfold w191320
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (w011581 hz hjc)
  have w970705 : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * w267276 P.e k b) := by
        simp [Ξ, hb, w667558 hΔ P k hb]
      rw [e]
      exact hK _
  have w489349 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (w014942 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, w970705 b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, w489349 b⟩
  have h₁ : w518610 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    w530912 K.subtype Subtype.val_injective φK j₁ H (by
      rw [w765285, show K.subtype j₁ = w949631 P.τ from w610478.symm]
      exact w837062 P.τ)
  have h₀ : w518610 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    w530912 K.subtype Subtype.val_injective φK j₀ H (by
      rw [w765285, show K.subtype j₀ = w949631 τ₀ by simp [j₀, w875038]]
      exact w837062 τ₀)
  obtain ⟨e, heE, he⟩ := w957890 v' φK w285175 w400209 H hj₁ w095346 w080892 h₁ h₀
  obtain ⟨g, hg⟩ := w109029 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact w588895 g ha
  have w451795 : w709496 k p a (g⁻¹ • τ₀) = w709496 k p (e a) τ₀ := by
    rw [← hg a]
    have h := w144036 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have w825478 : w709496 k p a P.τ ∈ K := by
    rw [← w667558 hΔ P k ha]
    exact hK _
  have w458570 : w709496 k p a (g⁻¹ • τ₀) ∈ K := (w014942 g⁻¹ k a a).1
  have w137586 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, w895501, inv_one, one_mul]
  have e₁ : (⟨_, w825478⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, w458570⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change w709496 k p a (g⁻¹ • τ₀) = _
      rw [w451795]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨w825478, w458570, ?_, ?_⟩
  · rw [e₂, w137586]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, w137586]
    exact (he a).2

end w387988
