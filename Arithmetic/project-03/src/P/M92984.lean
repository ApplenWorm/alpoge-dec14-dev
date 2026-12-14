module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField w439130.V

namespace w503824

section Values
variable {K L : Type} [Field K] [Field L]

theorem w557432 (z : v294081 K L) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [v294081.val, hx]

theorem v767216 (z : v294081 K L) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]
  exact map_zero z.φ

theorem v511997 (z : v294081 K L) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]
  exact map_one z.φ

def push {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (z : v294081 K F) : v294081 K L :=
  ⟨z.A, (algebraMap F L).comp z.φ⟩

theorem w924742 {F : Type} [Field F] [Algebra F L] (z : v294081 K F) (x : K) :
    (push L z).val x = algebraMap F L (z.val x) := by
  by_cases h : x ∈ z.A
  · simp [v294081.val, push, h]; rfl
  · simp [v294081.val, push, h]
end Values

section Spec
variable {k F : Type} [Field k] [Field F]

theorem w834195 (z : v294081 k F) (B : k[X]) (j : ℕ) : (w972464 z B).coeff j = z.val (B.coeff j) := by
  rw [w972464, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, v767216]

theorem w976776 (z : v294081 k F) (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = w972464 z (G.coeff i) := by
  rw [spec, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    ext j
    rw [w834195, coeff_zero, coeff_zero, v767216]

variable {L : Type} [Field L] [Algebra F L]

theorem w901830 (z : v294081 k F) (B : k[X]) : w972464 (push L z) B = (w972464 z B).map (algebraMap F L) := by
  ext j
  rw [w834195, coeff_map, w834195, w924742]

theorem w721194 (z : v294081 k F) (G : k[X][X]) :
    spec (push L z) G = (spec z G).map (mapRingHom (algebraMap F L)) := by
  ext1 i
  rw [w976776, coeff_map, w976776, w901830]
  rfl

theorem w973709 (P : F[X][X]) (a b : L) :
    (P.map (mapRingHom (algebraMap F L))).evalEval a b = P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b := by
  rw [evalEval, eval_map, ← coe_evalRingHom, hom_eval₂]
  congr 1
  · refine ringHom_ext (fun c => ?_) ?_ <;> simp
  · simp

theorem w171830 (z : v294081 k L) (P : k[X][X]) (a b : L) :
    (spec z P).evalEval a b = ∑ i ∈ P.support, (w972464 z (P.coeff i)).eval a * b ^ i := by
  simp [spec, evalEval, eval_finsetSum, eval_monomial]
end Spec


section Eval
variable {k E L : Type} [Field k] [Field E] [Algebra k E] [Field L]

theorem w921950 {z : v294081 E L} {z₀ : v294081 k L} (hO : Over z z₀) (B : k[X]) (hB : ∀ j, B.coeff j ∈ z₀.A)
    {u : E} (hu : u ∈ z.A) : aeval u B ∈ z.A ∧ z.val (aeval u B) = (w972464 z₀ B).eval (z.val u) := by
  let s : z.A := ∑ j ∈ B.support, ⟨algebraMap k E (B.coeff j), (hO _ (hB j)).1⟩ * ⟨u, hu⟩ ^ j
  have hs : (s : E) = aeval u B := by
    simp only [s, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [w557432 z (hs ▸ s.2)]
  have : (⟨aeval u B, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, w972464, eval_finsetSum]
  simp only [s, map_sum, map_mul, map_pow, eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← w557432, ← w557432, (hO _ (hB j)).2]

theorem w079487 {z : v294081 E L} {z₀ : v294081 k L} (hO : Over z z₀) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ z₀.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧
      z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) = (spec z₀ P).evalEval (z.val t) (z.val y) := by
  have hc := fun i => w921950 hO (P.coeff i) (hP i) ht
  let s : z.A := ∑ i ∈ P.support, ⟨aeval t (P.coeff i), (hc i).1⟩ * ⟨y, hy⟩ ^ i
  have hs : (s : E) = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
    simp only [s, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [w557432 z (hs ▸ s.2)]
  have : (⟨_, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, w171830]
  simp only [s, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← w557432, ← w557432, (hc i).2]
end Eval

section Ring
variable {K L : Type} [Field K] [Field L]

theorem v939105 (z : v294081 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (mul_mem ha hb), ← map_mul]
  rfl

theorem v422543 (z : v294081 K L) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := v939105 z hx hx'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

theorem v834441 (z : v294081 K L) {x p q : K} (hx : x ∈ z.A) (hq : q ∈ z.A) (hq' : q⁻¹ ∈ z.A) (h0 : q ≠ 0)
    (h : x = p / q) : z.val x = z.val (p) / z.val q := by
  have hp : p = x * q := by rw [h, div_mul_cancel₀ _ h0]
  rw [hp, v939105 z hx hq, mul_div_cancel_right₀ _ (v422543 z hq hq' h0)]
end Ring

section Adjoin
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem w856802 {t y x : E} (hx : x ∈ Algebra.adjoin k {t, y}) :
    ∃ P : k[X][X], x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  | algebraMap c => exact ⟨C (C c), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by rw [eval₂_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by rw [eval₂_mul]⟩

theorem w997823 {t y x : E} (hx : x ∈ k⟮t, y⟯) : ∃ P Q : k[X][X],
    Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ≠ 0 ∧
      x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y / Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := w856802 hr
  obtain ⟨Q, rfl⟩ := w856802 hs
  by_cases h : Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [h, div_zero, eval₂_zero, zero_div]
  · exact ⟨P, Q, h, rfl⟩

open Classical in
def w965108 (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff

theorem w993478 {S : Subring k} (P : k[X][X]) (h : ∀ c ∈ w965108 P, c ∈ S) (i j : ℕ) :
    (P.coeff i).coeff j ∈ S := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine h _ ?_
      simp only [w965108, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨i, hi, j, hj, rfl⟩
    · rw [notMem_support_iff.mp hj]
      exact zero_mem S
  · rw [notMem_support_iff.mp hi, coeff_zero]
    exact zero_mem S
end Adjoin

section Derivative
variable {k F : Type} [Field k] [Field F]

theorem w743349 (z : v294081 k F) : w972464 z 0 = 0 := by
  simp [w972464]

theorem w013080 (z : v294081 k F) (P : k[X][X]) (hP : ∀ i j, (P.coeff i).coeff j ∈ z.A) :
    spec z (derivative P) = derivative (spec z P) := by
  ext i j
  have hn : ∀ (R : Type) [CommRing R] (q : R[X]), (q * ((i : R[X]) + 1)).coeff j = q.coeff j * ((i : R) + 1) :=
    fun R _ q => by rw [show ((i : R[X]) + 1) = C ((i : R) + 1) by simp, coeff_mul_C]
  rw [w976776, coeff_derivative, coeff_derivative, w976776, w834195, hn, hn, w834195]
  have hc := hP (i + 1) j
  have hi : ((i : k) + 1) ∈ z.A := add_mem (natCast_mem _ i) (one_mem _)
  rw [v939105 z hc hi, w557432 z hi]
  congr 1
  have : (⟨(i : k) + 1, hi⟩ : z.A) = (i : z.A) + 1 := Subtype.ext (by push_cast; rfl)
  rw [this, map_add, map_natCast, map_one]
end Derivative

section Hom
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

theorem v259204 (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (p : F[X]) (a : K) :
    σ (aeval a p) = aeval (σ a) p := by
  rw [aeval_def, hom_eval₂, aeval_def]
  congr 1
  exact RingHom.ext hσ

theorem map_eval₂ (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (P : F[X][X]) (a b : K) :
    σ (P.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b) = P.eval₂ (aeval (σ a) : F[X] →ₐ[F] L).toRingHom (σ b) := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => v259204 σ hσ p a

theorem w910425 (σ τ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c)
    (hτ : ∀ c : F, τ (algebraMap F K c) = algebraMap F L c) {s : K} (hs : σ s = τ s) {x : K} (hx : x ∈ F⟮s⟯) :
    σ x = τ x := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff F x).mp hx
  rw [map_div₀, map_div₀, v259204 σ hσ, v259204 σ hσ, v259204 τ hτ, v259204 τ hτ, hs]
end Hom

section Algebraic
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem eval₂_mem {S : IntermediateField F L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) (P : F[X][X]) :
    P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b ∈ S := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hb _)
  change aeval a (P.coeff i) ∈ S
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => smul_mem _ (pow_mem ha _)

theorem w037219 {a b : L} (ha : IsAlgebraic F a) (P : F[X][X])
    (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0) (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0) :
    IsAlgebraic F b := by
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  let f : F[X] →+* algebraicClosure F L := (aeval (⟨a, haS⟩ : algebraicClosure F L)).toRingHom
  have hf : (algebraMap (algebraicClosure F L) L).comp f = (aeval a : F[X] →ₐ[F] L).toRingHom :=
    ringHom_ext (fun c => by simp [f]) (by simp [f])
  refine IsAlgebraic.restrictScalars F (S := algebraicClosure F L) ⟨P.map f, fun h => hP ?_, ?_⟩
  · rw [← hf, ← Polynomial.map_map, h, Polynomial.map_zero]
  · rw [aeval_def, eval₂_map, hf]
    exact hb

theorem w499799 {a b : L} (P Q R : F[X][X]) (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0)
    (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0)
    (hx : Transcendental F (Q.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b /
      R.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b)) : Transcendental F a := by
  intro ha
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  have w418262 : b ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr (w037219 ha P hP hb)
  exact hx (mem_algebraicClosure_iff.mp (div_mem (eval₂_mem haS w418262 Q) (eval₂_mem haS w418262 R)))
end Algebraic

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w939622 (s : K) : F[X] →+* F⟮s⟯ := (aeval (AdjoinSimple.gen F s)).toRingHom

theorem w516786 (s : K) (g : F[X]) : ((w939622 s g : F⟮s⟯) : K) = aeval s g := by
  simp [w939622]

theorem w850821 {s : K} (hs : Transcendental F s) : Function.Injective (w939622 (F := F) s) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra w713276
  have hg' : aeval s g = 0 := by rw [← w516786, hg]; rfl
  exact hs ⟨g, w713276, hg'⟩

def w223841 {L : Type} [Field L] [Algebra F L] {s : K} {s' : L} (hs : Transcendental F s)
    (hs' : Transcendental F s') : F⟮s⟯ ≃ₐ[F] F⟮s'⟯ :=
  (RatFunc.algEquivOfTranscendental s hs).symm.trans (RatFunc.algEquivOfTranscendental s' hs')

theorem w893472 {L : Type} [Field L] [Algebra F L] {s : K} {s' : L}
    (hs : Transcendental F s) (hs' : Transcendental F s') (g : F[X]) :
    w223841 hs hs' (w939622 s g) = w939622 s' g := by
  simp [w223841, w939622, RatFunc.algEquivOfTranscendental_symm_aeval,
    RatFunc.algEquivOfTranscendental_algebraMap]

theorem w080901 (P : F[X][X]) (s w : K) :
    aeval w (P.map (w939622 s)) = P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun g => w516786 s g

theorem w711162 {s w : K} (h : F⟮s, w⟯ = ⊤) : (↥F⟮s⟯)⟮w⟯ = ⊤ := by
  apply restrictScalars_injective F
  rw [adjoin_simple_adjoin_simple, restrictScalars_top]
  exact h

theorem w802934 {P : F[X][X]} {s w : K} (hP : P.map (w939622 s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : IsIntegral F⟮s⟯ w :=
  IsAlgebraic.isIntegral ⟨_, hP, by rw [w080901, hw]⟩

theorem v596929 {s w : K} (h : F⟮s, w⟯ = ⊤) (hw : IsIntegral F⟮s⟯ w) :
    Module.finrank F⟮s⟯ K = (minpoly F⟮s⟯ w).natDegree := by
  rw [← adjoin.finrank hw, w711162 h, finrank_top']

theorem w372673 {P : F[X][X]} {s w : K} (hP : P.map (w939622 s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : (minpoly F⟮s⟯ w).natDegree ≤ P.natDegree :=
  (natDegree_le_of_dvd (minpoly.dvd _ _ (by rw [w080901, hw])) hP).trans natDegree_map_le

variable {G : F[X][X]} {t y : K}

theorem v245173 (h : w887255 G t y) : FiniteDimensional F⟮t⟯ K :=
  Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)

theorem v944061 (h : w887255 G t y) : IsIntegral F⟮t⟯ y := by
  have := v245173 h
  exact IsIntegral.of_finite _ _

theorem v989476 (h : w887255 G t y) : (G.map (w939622 t)).natDegree = G.natDegree := by
  refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
  rw [map_ne_zero_iff _ (w850821 h.transcendental)]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h.natDegree_pos)

theorem w916322 (h : w887255 G t y) :
    ∃ c : F⟮t⟯, c ≠ 0 ∧ G.map (w939622 t) = minpoly F⟮t⟯ y * C c := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd F⟮t⟯ y (by rw [w080901]; exact h.root)
  have hP : G.map (w939622 t) ≠ 0 := by
    intro h0
    have hd := v989476 h
    rw [h0, natDegree_zero] at hd
    have := h.natDegree_pos
    omega
  have w307765 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have w795580 : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    have hm : (minpoly F⟮t⟯ y).natDegree = G.natDegree := by
      rw [h.natDegree_eq, ← v596929 h.adjoin_eq (v944061 h)]
    rw [natDegree_mul (minpoly.ne_zero (v944061 h)) w307765, v989476 h, hm] at hd
    omega
  refine ⟨Q.coeff 0, fun h0 => w307765 ?_, ?_⟩
  · rw [eq_C_of_natDegree_eq_zero w795580, h0, C_0]
  · rw [hQ, ← eq_C_of_natDegree_eq_zero w795580]

theorem v341076 [CharZero F] (h : w887255 G t y) :
    (derivative G).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  obtain ⟨c, hc, hG⟩ := w916322 h
  have hsep : (minpoly F⟮t⟯ y).Separable := (minpoly.irreducible (v944061 h)).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ y)
  rw [← w080901, ← Polynomial.derivative_map, hG, derivative_mul, derivative_C, mul_zero,
    add_zero, map_mul, aeval_C]
  exact mul_ne_zero hd ((_root_.map_ne_zero _).mpr hc)

theorem w160184 (h : w887255 G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (G.map (w939622 t)).eval₂ φ x = 0) : (minpoly F⟮t⟯ y).eval₂ φ x = 0 := by
  obtain ⟨c, hc, hG⟩ := w916322 h
  rw [hG, eval₂_mul, eval₂_C] at hx
  exact (mul_eq_zero.mp hx).resolve_right ((_root_.map_ne_zero φ).mpr hc)

def w843655 (h : w887255 G t y) : K ≃ₐ[F⟮t⟯] AdjoinRoot (minpoly F⟮t⟯ y) :=
  (topEquiv.symm.trans (equivOfEq (w711162 h.adjoin_eq).symm)).trans
    (adjoinRootEquivAdjoin F⟮t⟯ (v944061 h)).symm

theorem w948848 (h : w887255 G t y) : w843655 h y = AdjoinRoot.root (minpoly F⟮t⟯ y) := by
  have hy : equivOfEq (w711162 h.adjoin_eq).symm (topEquiv.symm y) = AdjoinSimple.gen F⟮t⟯ y := rfl
  simp only [w843655, AlgEquiv.trans_apply, hy, adjoinRootEquivAdjoin_symm_apply_gen]

def v973109 (h : w887255 G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : K →+* L :=
  (AdjoinRoot.lift φ x hx).comp (w843655 h : K →+* AdjoinRoot (minpoly F⟮t⟯ y))

theorem w438074 (h : w887255 G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) (a : F⟮t⟯) :
    v973109 h φ x hx (algebraMap F⟮t⟯ K a) = φ a := by
  have hc : (w843655 h : K →+* AdjoinRoot (minpoly F⟮t⟯ y)) (algebraMap F⟮t⟯ K a) =
      AdjoinRoot.of _ a :=
    (w843655 h).commutes a
  simp only [v973109, RingHom.coe_comp, Function.comp_apply, hc, AdjoinRoot.lift_of]

theorem w075640 (h : w887255 G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : v973109 h φ x hx y = x := by
  simp [v973109, w948848]
end Model

section Push
variable {k E F L : Type} [Field k] [Field E] [Algebra k E] [Field F] [Field L] [Algebra F L]

theorem w812383 {z : v294081 E L} {w975828 : v294081 k F} (hO : Over z (push L w975828)) (B : k[X])
    (hB : ∀ j, B.coeff j ∈ w975828.A) {u : E} (hu : u ∈ z.A) :
    aeval u B ∈ z.A ∧ z.val (aeval u B) = aeval (z.val u) (w972464 w975828 B) := by
  obtain ⟨h1, h2⟩ := w921950 hO B hB hu
  rw [w901830, eval_map, ← aeval_def] at h2
  exact ⟨h1, h2⟩

theorem w461018 {z : v294081 E L} {w975828 : v294081 k F} (hO : Over z (push L w975828)) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ w975828.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧ z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) =
      (spec w975828 P).eval₂ (aeval (z.val t) : F[X] →ₐ[F] L).toRingHom (z.val y) := by
  obtain ⟨h1, h2⟩ := w079487 hO P hP ht hy
  rw [w721194, w973709] at h2
  exact ⟨h1, h2⟩
end Push

section Degree
variable {k F L : Type} [Field k] [Field F] [Field L]

theorem w913325 (z : v294081 k F) {B : k[X]} (hB : B.Monic) : w972464 z B ≠ 0 := by
  intro h
  have := w834195 z B B.natDegree
  rw [h, coeff_zero, hB.coeff_natDegree, v511997] at this
  exact zero_ne_one this

theorem w125802 (z : v294081 k F) {G : k[X][X]} (h : w972464 z G.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [w976776, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), w743349]
  · rwa [w976776]

theorem w154081 (z : v294081 k F) {G : k[X][X]} (f : F[X] →+* L) (h : f (w972464 z G.leadingCoeff) ≠ 0) :
    (spec z G).map f ≠ 0 := by
  intro h0
  apply h
  rw [leadingCoeff, ← w976776, ← coeff_map, h0, coeff_zero]

theorem w765690 [Algebra F L] {x : L} (hx : Transcendental F x) {p : F[X]} (hp : p ≠ 0) : aeval x p ≠ 0 :=
  fun h => hx ⟨p, hp, h⟩
end Degree

theorem w992583 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g μ : Polynomial Ω} (hg : g ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ x, g.IsRoot x → (derivative g).eval x ≠ 0 ∧ μ.IsRoot x) : g.natDegree ≤ μ.natDegree := by
  classical
  have hnd : g.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    by_cases hr : g.IsRoot x
    · exact not_lt.mp fun hlt => (h x hr).1 ((one_lt_rootMultiplicity_iff_isRoot hg).mp hlt).2
    · rw [rootMultiplicity_eq_zero hr]
      exact zero_le_one
  calc g.natDegree = g.roots.card := IsAlgClosed.card_roots_eq_natDegree.symm
    _ = g.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
    _ ≤ μ.roots.toFinset.card := Finset.card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hg] at hx
        rw [Multiset.mem_toFinset, mem_roots hμ]
        exact (h x hx).2
    _ ≤ μ.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ.natDegree := card_roots' _

end w503824
end w387988.w897473
