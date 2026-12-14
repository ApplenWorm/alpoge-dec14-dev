import P.M99302
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing MvPolynomial
variable {Λ : v574918 l} {y y₀ : w295602 n R} {t t' : Fin l → R} {g u : w427199 n R} {w : w189449 l}

def v409239 (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem w172945 (k) (t : Fin l → R) : v409239 (Pi.single k 1) t = t k := by simp [v409239, dotProduct, Pi.single_apply]
theorem w608975 {ω : w707904 l} (h : ∀ k, v409239 (ω (Pi.single k 1)) t = t' k) (v) : v409239 (ω v) t = v409239 v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [v409239, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.w370112 (σ : Std H) : (w104045 H Λ : Set (w707904 l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : w707904 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.w026641 h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def w284578 (s : Finset (w707904 l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (v409239 (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def v208099 (y : w295602 n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ w617979 H R {0}, g *ᵥ y - y₀ ∈ w617979 H R (w912200 1) ∧ ad H.L R y₀ = v201174 H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem w490366 (s) (t : Fin l → R) : map φ (w284578 s t) = w284578 s (φ ∘ t) := by simp [w284578, v409239, dotProduct]
theorem w860917 (t : Fin l → R) : φ.mapMatrix (v201174 H t) = v201174 H (φ ∘ t) := by simp [v201174, diagonal_map, dotProduct]
theorem v208099.map (h2 : IsUnit (2 : R)) (h : v208099 H y t) : v208099 H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, w558780 φ h2 a, _, v525775 φ b, by rw [w026011]; exact fun i e => (map_sub φ _ _).symm.trans (v525775 φ c i e), by rw [← w600122, d, w860917]⟩
end
theorem Std.w772138 (σ : Std H) (h : v201174 H t = v201174 H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← w172945 k t, ← w172945 k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ w617979 H R (w915899 (l := l) 1)) : ∃ t, v208099 H y t :=
  let ⟨p, a, b⟩ := w874805 (v011509.w546576 σ) h; let ⟨t, c⟩ := σ.w605435 a; ⟨t, g, hg, p, a, b, c⟩
theorem w752999 (h : y ∈ w617979 H R (w912200 1)) : y ∈ w617979 H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, w912200])
theorem w161820.w600008 (γ : w161820 H R) (hu : u ∈ w938593 H Λ ⊤ 1) (h0 : y₀ ∈ w617979 H R {0}) (h : y - y₀ ∈ w617979 H R (w912200 1)) : u *ᵥ y - y₀ ∈ w617979 H R (w912200 1) := by
  convert add_mem ((w679883 (γ.w140362 hu)).1 _ h) (w294660 (γ.w171840.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.w648863 (σ : Std H) {ω} (h : ω ∈ w104045 H Λ) (e : ∀ v, v409239 (ω v) t = v409239 v t') : w284578 (σ.w370112 (Λ := Λ)).toFinset t' = w284578 (σ.w370112 (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := w685937 h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem w785362 [IsDomain R] {s : Finset (w707904 l)} (h : 1 ∈ s) (e : w284578 s t = w284578 s t') : ∃ ω ∈ s, ∀ v, v409239 (ω v) t = v409239 v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [w284578, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [w172945])))
  exact ⟨ω, a, w608975 fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem v208099.int {A : Type} [CommRing A] (φ : A →+* R) (γ : w161820 H R) {y : w295602 n A} (h : v208099 H (φ ∘ y) t) (a) : φ.IsIntegralElem (v409239 (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, w042049⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.w086024 g1
  have h1 := w257354 p2
  rw [w550753, w042049] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.w484050 g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (w405489 h1 i a a (by simp [w912200])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, w600122, Polynomial.eval_eq_sum_range]
  exact h2
theorem v208099.val {K : Type} [Field K] {O : ValuationSubring K} (δ : w112899 H O) {y : w295602 n O} {t} (h : v208099 H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ v208099 H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, w042049⟩ := h
  obtain ⟨u, u1, _, r1, k, w456038, w475049⟩ := w942703 δ g1
  obtain ⟨z, -, rfl⟩ := v011509.w468405.1 r1
  have h1 := (w679883 (w424003 _ r1).2).1 _ ((δ.map O.subtype).w600008 u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← w475049, w026011, show v011509.w150603 H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [v011509.w150603, mulVec_diagonal, e, v011509.w378349, p1 a]] at h1
  obtain ⟨q, w087246, w105579⟩ := w874805 (v011509.w546576 δ.w739279) (w724969 _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (w915899 (l := l) 1))))
  obtain ⟨t₀, w358612⟩ := δ.w739279.w605435 w087246
  refine ⟨t₀, δ.w739279.w772138 ?_, k, w456038, q, w087246, w105579, w358612⟩
  rw [← w860917, ← w358612, w600122, ← w042049, sub_eq_zero.1 (w428060 (sub_mem (v525775 O.subtype w087246) p1) (w752999 ?_))]
  convert sub_mem h1 (v525775 O.subtype w105579) using 1
  ext; simp
theorem w334141 {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem v208099.v584265 {k : Type} [Field k] (γ : w753623 H k) {y : w295602 n k} {t t'} (h : v208099 H y t) (h' : v208099 H y t') :
    w284578 (γ.w739279.w370112 (Λ := ⊤)).toFinset t' = w284578 (γ.w739279.w370112 (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, w042049⟩ := h
  obtain ⟨f, f1, q, w087246, w105579, w358612⟩ := h'
  obtain ⟨f', f2, -, w207706⟩ := γ.w086024 f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, w624511⟩, v, v1, e⟩ := γ.w530282 (v011509.w546576 γ.w739279) (v011509.w546576 γ.w739279) (mul_mem g1 f2)
  obtain ⟨u', w780697, -, w991243⟩ := γ.w340419 u1
  have h1 := w752999 (γ.w600008 w780697 p1 p2)
  rw [← mul_one g, ← w207706, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', w991243, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (w657437 (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (w752999 (γ.w600008 v1 w087246 w105579)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.w484050 s1).1 q
  rw [sub_eq_zero.1 (w428060 (sub_mem (w657437 (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) w087246) p1) h2),
    w042049, w358612] at h3
  refine γ.w739279.w648863 w624511 (w608975 fun j => ?_)
  obtain ⟨b, hb⟩ := γ.w739279.base.1 j
  obtain ⟨a, ha⟩ := v011509.w463425 (γ.w086024 s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [v201174, v201174, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (w172945 j t')

theorem w786551 (reg : w672629) : w763814 := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := w735034 reg σ
  obtain ⟨c2, -, h2⟩ := σ.w858857
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : w295602 n k, ∃ t, v208099 H y t := fun k _ _ u y =>
    let ⟨γ, δ, w510753⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.w215411 δ (w510753 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have w331914 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : w284578 (σ.w370112 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((w284578 (σ.w370112 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom w331914.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((w490366 _ _ _).trans (ht.v584265 w331914 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := w490366 (integralClosure A K).val.toRingHom (σ.w370112 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact w172945 j t ▸ e ▸ ht.int _ w331914.tow161820 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : w295602 n k) s, v208099 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = w284578 (σ.w370112 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, w747348, w583709⟩ := w958999 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := w334141 (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (w747348 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using w583709 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := v208099.val δ (y := β' ∘ X) (by
      have := ht.map e w331914.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have w823203 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at w823203
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (w284578 (σ.w370112 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, w490366, w490366, t1]), w490366, w490366]
    exact (hs.map lam (h2 k u).1.two).v584265 (γ.map (residue O)) w823203
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (w558780 φ γ.two ((w749008 γ.two).le hg)), by
      rwa [← mulVec_mulVec, w026011]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.w605435 (y := y) a
  obtain ⟨s', hs'⟩ := σ.w605435 (y := y') a'
  obtain ⟨ω, w802905, w538570⟩ := w785362 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.w413819 (Λ := ⊤) (by simpa using w802905)
  obtain ⟨g', -, w731638, -⟩ := γ.w086024 g1
  refine ⟨g, γ.w577893 ⟨g1, w, g2, by simpa using w802905⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [w550753, (γ.w484050 g1).1.w819044 w731638, hs, hs', show g * v201174 H s = v201174 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, w731638, mul_one, sub_self]
  rw [v201174, v201174, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (w538570 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end w581521.w476069
