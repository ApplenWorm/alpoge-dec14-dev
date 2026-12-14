module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655

variable {E : w198150} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace w006047

def w993787 (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem w783624 (p : MvPolynomial ι ℤ) : ((aeval (w993787 w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, w993787]

end w006047

open w006047

namespace v827334
variable (M : v827334 g w)

def w294808 : Fin M.dim → E.K := fun k => aeval w (M.base k)

def w663268 : Fin M.dim → gen w := fun k => aeval (w993787 w) (M.base k)

def w045246 : E.K := aeval w M.prim

def w331966 : gen w := aeval (w993787 w) M.prim

theorem w051241 (k : Fin M.dim) : (M.w663268 k : E.K) = M.w294808 k := w783624 _

theorem w815931 : (M.w331966 : E.K) = M.w045246 := w783624 _

def w551036 : w198150 where
  K := E.K
  τ := Fin M.dim
  y := M.w294808
  indep := M.indep

@[reducible] def w837835 : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.w663268).toRingHom.toAlgebra

attribute [local instance] w837835

theorem v815315 (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.w294808 a := by
  show (gen w).val (aeval M.w663268 a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.w051241 k)

theorem v598205 : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [v815315] at this
  exact this

instance v602624 : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.v598205

@[reducible] def w879680 : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] w879680

instance v648322 : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem w866699 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ v064536 w ↔
      q.eval₂ (aeval (R := ℤ) M.w294808).toRingHom (aeval w u) = 0 := by
  rw [v064536, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.w294808).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.w294808 p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def w617844 : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] w978860 M.w294808 := M.indep.aevalEquiv

theorem w839282 (a : MvPolynomial (Fin M.dim) ℚ) : (M.w617844 a : E.K) = aeval M.w294808 a :=
  M.indep.algebraMap_aevalEquiv a

theorem w162823 {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (w978860 M.w294808) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.w617844.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, v815315]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← w839282, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.w617844 (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, v815315]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← w839282]
    rfl

theorem w795608 {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    w036980 (Subtype.val '' J) = Subtype.val '' w036980 J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have w003997 : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, w003997.symm⟩
    obtain ⟨v, w573381, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← w003997])
    exact this ▸ w573381
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem w131733 (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    w036980 {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.w294808 D * y} =
    Subtype.val '' w036980 (w008211 O (map (algebraMap ℤ ℚ) D)) := by
  have w239453 : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.w294808 D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, v815315, aeval_map_algebraMap]
  have w513829 : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.w294808 D * y} =
      Subtype.val '' w008211 O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, w239453]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, w239453]⟩
  rw [w513829]
  refine w795608 (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [w239453, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.w294808 (map (algebraMap ℤ ℚ) D) = aeval M.w294808 (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem v679485 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (w978860 M.w294808) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.w617844.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.w617844 a : w978860 M.w294808) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [w839282, v815315]

theorem w572885 {x : gen w} (hx : IsIntegral (w978860 M.w294808) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, w000881⟩ := hx
  refine ⟨p.map M.w617844.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.w617844.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.w617844.symm.toRingHom) = algebraMap (w978860 M.w294808) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.w617844.symm c) : gen w) : E.K) = (c : E.K)
    rw [v815315, ← w839282, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans w000881

end v827334
end w439130.w364882
