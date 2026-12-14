import P.M89269

set_option autoImplicit false
noncomputable section
namespace w581521.H.w314652
open Matrix Complex w581521.L
open NormedSpace (exp)
variable {D : w063846} {x : w295602 D.n ℝ} {u u' : w427199 D.n ℂ}

theorem w833574 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def w247873 (u : w427199 D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, w938593 D.L (v337716 x) v → w938593 D.L (v337716 x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem w255912 (h : w247873 D u) (Z : w295602 D.n ℝ) : w247873 D (u * ad D.L ℂ (v337716 Z) - ad D.L ℂ (v337716 Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (w833574 ((((w804872 (v926915 D.L (v337716 x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (v337716 Z) = ad D.L ℂ (v337716 (t • Z)) := by
    rw [show v337716 (t • Z) = (t : ℂ) • v337716 Z from funext fun _ => ofReal_mul _ _, w758509, coe_smul]
  have c : exp (ad D.L ℂ (v337716 (t • Z))) *ᵥ v337716 x = v337716 (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [w801708, w108612]
    exact congrArg (· *ᵥ v337716 x) (NormedSpace.map_exp (ofRealHom.mapMatrix : w427199 D.n ℝ →+* w427199 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := w755093 (ad D.L ℂ (v337716 (t • Z)))
  have g := w206903 (L := D.L) (v337716 (t • Z))
  have k := (g.v308409 i).up (mul_eq_one_comm.1 i) (h _ (w421469 (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (v337716 x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem v407508 {c : w295602 D.n ℂ} (h : w247873 D (ad D.L ℂ c)) (m : x ∈ D.X) : D.w046811 x *ᵥ c = 0 := by
  let N : Submodule ℂ (w295602 D.n ℂ) :=
    { carrier := {c | w247873 D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [w512220, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [w611040, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [w758509, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from funext fun k => by
      simp [v337716, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (w247873 D) (w343292 c _)).mpr (w255912 a _))
  have p : x ∈ w715738 D.L := connectedComponentIn_subset _ _ m
  have w246440 := w906345 p
  have w573381 : ∀ a, v926915 D.L (v337716 x) *ᵥ a = I • ad D.L ℂ (v337716 x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ w825663 D.L ℂ *ᵥ v926915 D.L (v337716 x) *ᵥ b = -((v926915 D.L (v337716 x) *ᵥ a) ⬝ᵥ w825663 D.L ℂ *ᵥ b) := fun a b => by
    rw [w573381, w573381, smul_dotProduct, w519622, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have w802905 : ∀ c ∈ N, ∀ v, v926915 D.L (v337716 x) *ᵥ v = -v → v ⬝ᵥ w825663 D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (v337716 x)
    rw [w938593.wt w246440 (a x m v (by
      simp only [w938593, w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), w573381, w567354, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, w519622, w605519, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, w573381, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ w825663 D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (w084195 p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : v926915 D.L (v337716 x) *ᵥ c ∈ N := by
    rw [w573381, w605519]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : v926915 D.L (v337716 x) *ᵥ v926915 D.L (v337716 x) *ᵥ c = -(v926915 D.L (v337716 x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact w802905 c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, w246440, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((w573381 c).symm.trans (nd _ fun z => (w891079 _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize v926915 D.L (v337716 x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w605519 z (_ *ᵥ q), mulVec_neg, w605519 d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← w519622, w198395, w802905 _ (id _ r t) d d2]]
  simp
theorem triv (a : w954675 D.L u) (e : u * u' = 1) (h : w247873 D u) (Z : w295602 D.n ℝ) (m : x ∈ D.X) :
    D.w046811 x *ᵥ (u *ᵥ v337716 Z - v337716 Z) = 0 := v407508 (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (w804872 (v926915 D.L (v337716 z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, w550753, sub_mul, ← a]
  exact w255912 h Z z k w c) m
theorem w994363 (ch : N.w722121) (w109143 : N.w781405) {S : Set (w295602 D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.v132842 x) * u * D.v132842 x = 0) : w247873 D u := by
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, w938593 D.L (v337716 x) v → w938593 D.L (v337716 D.y₀) (w651116 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, w938593 D.L (v337716 D.y₀) v → w938593 D.L (v337716 x) (w651116 (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      w651116 (ad D.L ℂ (D.co D.y₀ x)) * w651116 (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ w253539).2 x m
    have w915672 := ((w109143 D).2.2 _ w253539).2.1 _ c1
    have g := w226215 w915672
    have i := w083234 w915672
    have t := w938593.w118672 (w906345 (connectedComponentIn_subset _ _ m)) (g.w246440 i (w906345 D.mem)) (by
      rw [w938593, ← w957593]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.v308409 i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (v337716 D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, w651116 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : w295602 D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((w804872 (v926915 D.L (v337716 D.y₀)) - 1) * w651116 (-ad D.L ℂ ξ) * u * w651116 (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((w804872 (v926915 D.L (v337716 D.y₀)) - 1).map MvPolynomial.C * w651116 (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      w651116 (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : w427199 D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (w543396.w600122 (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, w651116, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [w938593, ← w957593] at q ⊢
  have r := congrArg (· *ᵥ w651116 (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end w581521.H.w314652
