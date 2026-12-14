module
public import P.M33301

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField w439130.V w387988.w897473

namespace w932448

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem w092248 (hM : w887255 G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem v245173 (hM : w887255 G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem v221275 (hM : w887255 G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := v245173 hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), w092248 hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def tov893965 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem w302235 : (algebraMap k⟮t⟯ K).comp (tov893965 k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [tov893965]
  · simp [tov893965]

theorem w354607 (hM : w887255 G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra w713276
  have hinj : Function.Injective (tov893965 k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, w302235] at this
    exact this
  have hq : r.map (tov893965 k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (tov893965 k t)) = 0 := by
    rw [aeval_def, eval₂_map, w302235]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [v221275 hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem w436883 (hM : w887255 G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := v245173 hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      w092248 hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem w678888 (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def w766041 [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem v616541 {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem w856989 [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ w766041 p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact v616541 (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem w303945 (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem w551482 (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => w303945 A _ (h n))

theorem v602381 {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem v013988 (z : v294081 k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [v294081.val]

theorem w947792 (z : v294081 k F) (p : z.A[X]) : w972464 z (p.map z.A.subtype) = p.map z.φ := by
  unfold w972464
  simp only [coeff_map, Subring.coe_subtype, v013988]
  apply v602381
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem w462897 (z : v294081 k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, w947792]
  apply v602381
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem w973709 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem w712243 (hM : w887255 G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (w112793 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have w795580 : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have w736210 : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := w678888 G₁ (w795580 ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with w350856
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply w354607 hM
    · rw [natDegree_map_eq_of_injective hinj, ← w795580]
      exact hr
    · rw [eval₂_map, w350856, eval₂_sub, eval₂_mul, eval₂_mul, hp, w736210, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, w350856, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, w112793, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (w369815 : D →+* K) (w649606 : D →+* F) (b : D)

def w469391 (hb : w369815 b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := w369815) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {w369815 w649606 b}

theorem w483749 (hb : w369815 b ≠ 0) (p : D) : w469391 w369815 b hb (algebraMap D _ p) = w369815 p :=
  IsLocalization.lift_eq _ _

theorem w031896 (hK : w369815 b ≠ 0) (hF : w649606 b ≠ 0) (w441061 : ∀ p, w369815 p = 0 → w649606 p = 0)
    (x : Localization.Away b) (hx : w469391 w369815 b hK x = 0) : w469391 w649606 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (w469391 w369815 b hK) hs
  have h2 := congrArg (w469391 w649606 b hF) hs
  rw [map_mul, w483749, w483749] at h1 h2
  rw [hx, zero_mul] at h1
  rw [w441061 p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def w640780 (hK : w369815 b ≠ 0) (hF : w649606 b ≠ 0) (w441061 : ∀ p, w369815 p = 0 → w649606 p = 0) : v294081 K F where
  A := (w469391 w369815 b hK).range
  φ := (Ideal.Quotient.lift _ (w469391 w649606 b hF) fun x hx => w031896 hK hF w441061 x hx).comp
    (RingHom.quotientKerEquivRange (w469391 w369815 b hK)).symm.toRingHom

variable (hK : w369815 b ≠ 0) (hF : w649606 b ≠ 0) (w441061 : ∀ p, w369815 p = 0 → w649606 p = 0)

theorem w986323 (p : D) : (w640780 hK hF w441061).val (w369815 p) = w649606 p := by
  have hx := w483749 hK p
  have hmem : w369815 p ∈ (w640780 hK hF w441061).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (w469391 w369815 b hK)).symm ⟨w369815 p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [v294081.val]
  split_ifs
  change Ideal.Quotient.lift _ (w469391 w649606 b hF) (fun x hx => w031896 hK hF w441061 x hx)
    ((RingHom.quotientKerEquivRange (w469391 w369815 b hK)).symm ⟨w369815 p, hmem⟩) = w649606 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact w483749 hF p

theorem w513836 (p : D) : w369815 p ∈ (w640780 hK hF w441061).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem w517717 {g : K} {p : D} (h : w369815 p = w369815 b * g) : g ∈ (w640780 hK hF w441061).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end w932448

open w932448 in
theorem w062171 : w932448 := by
  intro k K _ _ _ _ G t y hM Γ w719322
  classical
  choose Q hQ P hP using w436883 hM
  have w736210 : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with w832117
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr w736210
  set H := ℓ * ∏ g ∈ Γ, Q g with w736681
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with w591657
  set B := ℓ * W with w332491
  have w536209 : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [w332491, w591657, w736681]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with w902749
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [w332491, w591657, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [w902749, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (w719322 ∪ w766041 G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => w766041 (N g)) with w603800
  refine ⟨Γ₀, B, fun c hc => by simp [w603800, hc], w536209, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [w603800, hi]
    · simp [w603800, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' w112793 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := w551482 z₀.A G (w856989 fun c hc => hmem c (by simp [w603800, hc]))
  obtain ⟨W₁, hW₁⟩ := w303945 z₀.A W (v616541 fun c hc => hmem c (by simp [w603800, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    w551482 z₀.A _ (w856989 fun c hc => hmem c (by
      simp only [w603800, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set w369815 : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with w389342
  set w649606 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with w778152
  have w551748 : ∀ p : z₀.A[X][X], w369815 p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have w558400 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, w332491, w832117, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : w369815 (C b₁) ≠ 0 := by
    rw [w389342, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, w558400]
    intro h
    exact w536209.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : w649606 (C b₁) ≠ 0 := by
    rw [w778152, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← w947792, w558400]
    exact hBt
  have w441061 : ∀ p, w369815 p = 0 → w649606 p = 0 := fun p hp =>
    w712243 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← w973709, ← w462897, hG₁]; exact w112793)
      (fun h => hF (by rw [w778152, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), w369815 (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ w649606 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [w389342], ?_⟩
    rw [w778152, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← v013988]
  have w257393 : Over (w640780 hK hF w441061) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨w513836 hK hF w441061 _, w986323 hK hF w441061 _⟩
  refine ⟨w640780 hK hF w441061, ⟨fun g hg => ?_, fun q => ?_⟩, w257393, ?_, ?_⟩
  · obtain ⟨N₁, w318545⟩ := hN₁ g hg
    apply w517717 hK hF w441061 (p := N₁)
    rw [w551748, w318545, hN g hg, w389342, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, w558400]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (w257393 _ (hz₀.2 q)).1
  · have h := w986323 hK hF w441061 (C X)
    rwa [show w369815 (C X) = t by simp [w389342], show w649606 (C X) = t' by simp [w778152]] at h
  · have h := w986323 hK hF w441061 X
    rwa [show w369815 X = y by simp [w389342], show w649606 X = y' by simp [w778152]] at h

end w439130.w843312
