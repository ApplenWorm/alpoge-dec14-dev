import P.M43109
import P.M59132
import P.M98392
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425 IntermediateField
noncomputable section

section
variable {k ι A B : Type} [Field k] [Fintype ι] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
def w229635 (k : Type) [Field k] [Algebra k A] (z η : ι → A) : MvPolynomial ι k →+ A :=
  AddMonoidHom.mk' (fun P => ∑ i, aeval z (pderiv i P) * η i) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
theorem w068871 (z η : ι → A) (P : MvPolynomial ι k) : w229635 k z η P = ∑ i, aeval z (pderiv i P) * η i := rfl
theorem w063663 (z η : ι → A) (P Q : MvPolynomial ι k) :
    w229635 k z η (P * Q) = aeval z P * w229635 k z η Q + aeval z Q * w229635 k z η P := by
  simp only [w068871, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc]
theorem w804274 (z η : ι → A) (c : k) : w229635 k z η (C c) = 0 := by simp [w068871]
theorem w094920 (z η : ι → A) (j : ι) : w229635 k z η (X j) = η j := by
  rw [w068871, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ h => by simp [pderiv_X_of_ne h.symm]]
  simp
theorem w328385 (y η : ι → A) (c : A) (P : MvPolynomial ι k) :
    ∃ r, aeval (fun i => y i + c * η i) P = aeval y P + c * (w229635 k y η P + c * r) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [w804274]⟩
  | add P Q hP hQ =>
    obtain ⟨r, h⟩ := hP
    obtain ⟨r', h'⟩ := hQ
    exact ⟨r + r', by simp only [map_add, h, h']; ring⟩
  | mul_X P j hP =>
    obtain ⟨r, h⟩ := hP
    exact ⟨w229635 k y η P * η j + r * y j + c * r * η j, by simp only [map_mul, h, w063663, w094920, aeval_X]; ring⟩

theorem w533047 {κ : Type} [Field κ] [Algebra k κ] {n : ℕ} (T : Submodule κ (ι → κ)) (c₀ : Matrix (Fin n) ι κ)
    (h : ∀ η ∈ T, c₀.mulVec η = 0 → η = 0) : ∃ P : MvPolynomial (Fin n × ι) k, P ≠ 0 ∧ ∀ c : Fin n × ι → k, eval c P ≠ 0 →
      ∀ η ∈ T, (Matrix.of fun a i => algebraMap k κ (c (a, i))).mulVec η = 0 → η = 0 := by
  classical
  obtain ⟨g, hg⟩ := (c₀.toLin'.domRestrict T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun η hη => Subtype.ext (h η η.2 hη))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix ι (Fin n) κ, ∀ η ∈ T, Λ.mulVec (c₀.mulVec η) = η := ⟨LinearMap.toMatrix' (T.subtype.comp g),
    fun η hη => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hg ⟨η, hη⟩))⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin n × ι) κ, ∀ c : Fin n × ι → κ,
      eval c Q = (1 - Λ * c₀ + Λ * Matrix.of fun a i => c (a, i)).det :=
    ⟨(Matrix.of fun i j => C ((1 - Λ * c₀ : Matrix ι ι κ) i j) + ∑ a, C (Λ i a) * X (a, j)).det, fun c => by
      rw [RingHom.map_det]
      congr 1
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_add, eval_C, map_sum, map_mul, Matrix.of_apply, eval_X]⟩
  obtain ⟨d, hd⟩ := ne_zero_iff.1 (show Q ≠ 0 from fun e => by
    have := hQ fun p => c₀ p.1 p.2
    rw [e, map_zero, show (Matrix.of fun a i => c₀ a i) = c₀ from rfl, sub_add_cancel, Matrix.det_one] at this
    exact zero_ne_one this)
  obtain ⟨φ, h1, h2⟩ := C.w274099 (algebraMap k κ) _ hd
  refine ⟨∑ d ∈ Q.support, monomial d (φ (Q.coeff d)), ne_zero_iff.2 ⟨d, by simp [coeff_sum, coeff_monomial, hd, h2]⟩,
    fun c hc η hη h0 => Matrix.eq_zero_of_mulVec_eq_zero (M := 1 - Λ * c₀ + Λ * Matrix.of fun a i => algebraMap k κ (c (a, i)))
      (fun e => hc ?_) ?_⟩
  · rw [← map_zero φ, ← e, ← hQ fun p => algebraMap k κ (c p), eval_eq _ Q, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial, ← h1, Finsupp.prod, map_prod]
    simp only [map_pow]
  · rw [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, hΛ η hη]
    simp
end

variable {k : Type} [Field k] [IsAlgClosed k] (S : w593071 k) {D : Ideal S.R}
theorem w161852 (h : S.v445937 D) : ∃ π ∈ D, ∀ a ∈ D, ∃ s ∉ D, ∃ b, s * a - π * b ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, ht⟩ := S.w211147
  obtain ⟨O, hc⟩ := w955610.D.w219048 y h.1 (hy.le.trans h.2.1)
  obtain ⟨⟨w, rfl⟩, hf⟩ := w803503.w834430 (by rw [show w001567 k y = S.I from hy]; exact S.normal) ht hc (h.2.2.trans (by
    rw [← (S.w023851 hy.ge).1 hy, v159054, show adjoin k (Set.range y) = ⊤ from ht]
    exact topEquiv.trdeg_eq))
  have h0 : ∀ Q ∉ D, aeval y Q ≠ 0 := fun Q hQ e => hQ (h.2.1 (hy.le e))
  have h1 : w.val w.w405995 < 1 := w.w263539.1 w.w275531.le
  obtain ⟨π, s₀, hs, e⟩ := (hf w.w405995).1 h1.le
  have e := (eq_div_iff (h0 _ hs)).1 e
  refine ⟨π, (hc.2.2 _).2 ((w803503.w748729 w).2 ?_), fun a ha => ?_⟩
  · rw [← e, map_mul]
    exact (mul_le_of_le_one_right' (w803503.w713358 hc.1 hc.2.1 s₀)).trans_lt h1
  · obtain ⟨b, s, hs', e'⟩ := (hf (aeval y a / w.w405995)).1 (show w.val _ ≤ 1 by
      rw [map_div₀, w.w275531]
      exact div_le_one_of_le₀ (w.w263539.2 ((w803503.w748729 w).1 ((hc.2.2 a).1 ha))) zero_le')
    refine ⟨s * s₀, fun hm => (h.1.mem_or_mem hm).elim hs' hs, b, hy.le (show aeval y _ = 0 from ?_)⟩
    rw [div_eq_div_iff w.w366030 (h0 _ hs')] at e'
    simp only [map_sub, map_mul, ← e]
    linear_combination aeval y s₀ * e'

theorem w138504 (h : S.v445937 D) {κ : Type} [Field κ] [Algebra k κ] [CharZero κ] (z : S.ι → κ) (hz : w001567 k z = D) :
    ∃ g : Fin S.n → S.R, ∀ η, (∀ P ∈ S.I, w229635 k z η P = 0) → (∀ a, w229635 k z η (g a) = 0) → η = 0 := by
  obtain ⟨π, hπ, hp⟩ := w161852 S h
  haveI := h.1
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (S.R ⧸ D)
  obtain ⟨e⟩ : Nonempty (Fin S.n ≃ Option b) := Cardinal.eq.1 (by
    rw [Cardinal.mk_option, hb.cardinalMk_eq_trdeg, Cardinal.mk_fin, h.2.2])
  choose x hx using fun i : b => Ideal.Quotient.mk_surjective (i : S.R ⧸ D)
  refine ⟨fun a => (e a).elim π x, fun η h1 h2 => _root_.funext fun i => (w094920 (k := k) z η i).symm.trans ?_⟩
  have h3 : ∀ o : Option b, w229635 k z η (o.elim π x) = 0 := fun o => by simpa using h2 (e.symm o)
  let j : (S.R ⧸ D) →+* κ := Ideal.Quotient.lift D (aeval z : S.R →ₐ[k] κ).toRingHom fun a ha => hz.ge ha
  have hj : Function.Injective j := RingHom.lift_injective_of_ker_le_ideal _ _ hz.le
  let R := Algebra.adjoin k (Set.range (Subtype.val : b → S.R ⧸ D))
  letI : Algebra R κ := (j.comp R.val.toRingHom).toAlgebra
  refine C.w420516 (R := R) (hj.comp Subtype.val_injective) (aeval z : S.R →ₐ[k] κ).toRingHom _ (w063663 z η) (fun a ha => ?_)
    (fun ⟨c, hc⟩ => ?_) _ ((hb.isAlgebraic.isAlgebraic (Ideal.Quotient.mk D (X i))).algHom (⟨j, fun _ => rfl⟩ : _ →ₐ[R] κ))
  · obtain ⟨s, hs, c, hc⟩ := hp a (hz.le ha)
    have := h1 _ hc
    rw [map_sub, w063663, w063663, show aeval z a = 0 from ha, show aeval z π = 0 from hz.ge hπ,
      show w229635 k z η π = 0 from h3 none] at this
    simpa [show aeval z s ≠ 0 from fun e => hs (hz.le e)] using this
  · suffices ∃ a, Ideal.Quotient.mk D a = c ∧ w229635 k z η a = 0 by
      obtain ⟨a, rfl, h⟩ := this
      exact ⟨a, rfl, h⟩
    induction hc using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨x i, hx i, h3 (some i)⟩
    | algebraMap r => exact ⟨C r, rfl, w804274 z η r⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨Q, rfl, h⟩ := hy
      obtain ⟨Q', rfl, h'⟩ := hy'
      exact ⟨Q + Q', map_add .., by rw [map_add, h, h', add_zero]⟩
    | mul y y' _ _ hy hy' =>
      obtain ⟨Q, rfl, h⟩ := hy
      obtain ⟨Q', rfl, h'⟩ := hy'
      exact ⟨Q * Q', map_mul .., by rw [w063663, h, h', mul_zero, mul_zero, add_zero]⟩

theorem w784427 [CharZero k] (h : S.v445937 D) {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.v893965 y)
    {O : ValuationSubring Ω} (hc : w082618 O y D) : ∃ (u : Fin S.n → S.R) (θ : S.R),
      (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) ∧ ∀ y', S.w662836 y' →
        (∀ a, aeval y' (u a) = aeval y (u a)) → O.valuation (aeval y θ - aeval y' θ) < 1 → y' = y := by
  obtain ⟨κ, _, _, ρ, -, hρ, hk, -⟩ := w955610.D.v711957 O hc.1
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  letI : Algebra k O := ((algebraMap k Ω).codRestrict O hc.1).toAlgebra
  have w573381 : ∀ (w : S.ι → O) (P : S.R), O.subtype (aeval w P) = aeval (O.subtype ∘ w) P := fun w P =>
    w397785 _ w fun _ => rfl
  have hr : ∀ (w : S.ι → O) (P : S.R), ρ (aeval w P) = aeval (ρ ∘ w) P := fun w P => w397785 _ w fun _ => hρ _
  obtain ⟨y, rfl⟩ : ∃ y₀ : S.ι → O, O.subtype ∘ y₀ = y := ⟨fun i => ⟨y i, hc.2.1 i⟩, rfl⟩
  obtain ⟨g, hg⟩ := w138504 S h (ρ ∘ y) (Ideal.ext fun P => by
    rw [hc.2.2, ← w573381]; exact (Eq.congr_left (hr y P).symm).trans (hk _))
  let T : Submodule κ (S.ι → κ) :=
    { carrier := {η | ∀ P ∈ S.I, w229635 k (ρ ∘ y) η P = 0}
      add_mem' := fun {a b} ha hb P hP => by
        simpa only [w068871, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_zero] using congrArg₂ (· + ·) (ha P hP) (hb P hP)
      zero_mem' := fun P _ => by simp [w068871]
      smul_mem' := fun c a ha P hP => by
        simpa only [w068871, Pi.smul_apply, smul_eq_mul, mul_left_comm c, Finset.mul_sum, mul_zero] using
          congrArg (c * ·) (ha P hP) }
  obtain ⟨P, hP, hP'⟩ := w533047 (k := k) T (Matrix.of fun a i => aeval (ρ ∘ y) (pderiv i (g a)))
    fun η hη h0 => hg η hη (congrFun h0)
  obtain ⟨c, h1, h2⟩ := w265628 (k := k) (K := k) (O.subtype ∘ y) S.n ((S.w023851 hy.ge).1 hy) (MvPolynomial.map (algebraMap k Ω) P)
    fun e => hP (map_injective _ (algebraMap k Ω).injective (e.trans (map_zero _).symm))
  have h3 := hP' c fun e => h1 ((map_eval (algebraMap k Ω) c P).symm.trans (by rw [e, map_zero]))
  let u : Fin S.n → S.R := fun a => ∑ i, C (c (a, i)) * X i
  have h2 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval (O.subtype ∘ y) (u a))) ((O.subtype ∘ y) i) := by
    rwa [show (fun a => aeval (O.subtype ∘ y) (u a)) = fun a => ∑ i, c (a, i) • (O.subtype ∘ y) i from
      _root_.funext fun a => by simp only [u, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]]
  choose ψ h4 h5 using fun i => w879741 _ (h2 i)
  have w911673 : ∀ (w : S.ι → Ω) i, aeval w ((ψ i).eval₂ (aeval u : _ →ₐ[k] S.R).toRingHom (X i)) =
      (ψ i).eval₂ (aeval fun a => aeval w (u a) : _ →ₐ[k] Ω).toRingHom (w i) := fun w i => by
    rw [← comp_aeval, ← aeval_X (R := k) w i]
    exact Polynomial.hom_eval₂ _ _ (aeval w : S.R →ₐ[k] Ω).toRingHom _
  have h7 : ∀ w, S.w662836 w → (∀ a, aeval w (u a) = aeval (O.subtype ∘ y) (u a)) → ∀ i,
      (ψ i).eval₂ (aeval fun a => aeval (O.subtype ∘ y) (u a) : _ →ₐ[k] Ω).toRingHom (w i) = 0 := fun w hw e i => by
    rw [← _root_.funext e, ← w911673]
    exact hw (hy.le ((w911673 _ i).trans (h5 i)))
  obtain ⟨t, ht⟩ := w955610.D.w611696 (k := k) _ (((Set.Finite.pi' fun i => Polynomial.finite_setOf_isRoot
    ((h4 i).map (aeval fun a => aeval (O.subtype ∘ y) (u a) : _ →ₐ[k] Ω).toRingHom).ne_zero).preimage
      (f := fun w : S.ι → O => O.subtype ∘ w) (Function.Injective.comp_left Subtype.val_injective).injOn).image (ρ ∘ ·))
  refine ⟨u, ∑ i, C (t i) * X i, h2, fun y' hy' e hθ => ?_⟩
  obtain ⟨y', rfl⟩ : ∃ y₀ : S.ι → O, O.subtype ∘ y₀ = y' := ⟨fun i => ⟨y' i, w010482 O _
    (w803503.w713358 hc.1 fun a => w803503.w713358 hc.1 hc.2.1 _) ⟨ψ i, h4 i, h7 y' hy' e i⟩⟩, rfl⟩
  have w376869 : ρ ∘ y = ρ ∘ y' := ht ⟨y, fun i => (Polynomial.eval_map _ _).trans (h5 i), rfl⟩
    ⟨y', fun i => (Polynomial.eval_map _ _).trans (h7 _ hy' e i), rfl⟩ (by
      rw [← w573381, ← w573381, ← map_sub] at hθ
      have := (hk (aeval y (∑ i, C (t i) * X i : S.R) - aeval y' (∑ i, C (t i) * X i : S.R))).2 hθ
      rw [map_sub, hr, hr, sub_eq_zero] at this
      simpa only [map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def] using this)
  by_contra w713276
  obtain ⟨i, hi⟩ := Function.ne_iff.1 w713276
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => O.valuation (y' j - y j : O)) ⟨i, Finset.mem_univ i⟩
  choose η hη using fun i => (O.valuation_le_iff _ _).1 (hj i (Finset.mem_univ i))
  have hη : ∀ i, η i * (y' j - y j) = y' i - y i := fun i => Subtype.ext (hη i)
  have h0 : y' j - y j ≠ 0 := fun e => hi (congrArg O.subtype (sub_eq_zero.1 (by rw [← hη i, e, mul_zero])))
  have w004267 : ∀ P : S.R, aeval (O.subtype ∘ y') P = aeval (O.subtype ∘ y) P → w229635 k (ρ ∘ y) (ρ ∘ η) P = 0 := fun P e => by
    obtain ⟨r, h⟩ := w328385 y η (y' j - y j) P
    rw [← w573381, ← w573381] at e
    rw [show (fun i => y i + (y' j - y j) * η i) = y' from _root_.funext fun i => by rw [mul_comm, hη, add_sub_cancel],
      show aeval y' P = aeval y P from Subtype.ext e, left_eq_add, mul_eq_zero, or_iff_right h0] at h
    have := congrArg ρ h
    rw [map_add, map_mul, map_sub, show ρ (y j) = ρ (y' j) from congrFun w376869 j, sub_self, zero_mul, add_zero, map_zero] at this
    simpa only [w068871, map_sum, map_mul, hr, Function.comp_apply] using this
  have := congrFun (h3 (ρ ∘ η) (fun P hP => w004267 P ((hy' hP).trans (hy.ge hP).symm)) (_root_.funext fun a => by
    have := w004267 _ (e a)
    simp only [u, map_sum, w063663, w804274, w094920, mul_zero, add_zero, aeval_C] at this
    exact this)) j
  rw [Function.comp_apply, mul_right_cancel₀ h0 ((hη j).trans (one_mul _).symm), map_one] at this
  exact one_ne_zero this

omit [IsAlgClosed k] in
theorem w940072 {Ω σ : Type} [Field Ω] [Algebra k Ω] (u : σ → Ω) (r : Ω) (χ : MvPolynomial (Option σ) k) :
    aeval (fun o => Option.elim o r u) χ = ((optionEquivLeft k σ χ).map (aeval u : _ →ₐ[k] Ω).toRingHom).eval r ∧
    aeval (fun o => Option.elim o r u) (pderiv none χ) =
      ((optionEquivLeft k σ χ).map (aeval u : _ →ₐ[k] Ω).toRingHom).derivative.eval r := by
  induction χ using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hP, hQ, and_self]
  | mul_X P o hP =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.map_mul, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, hP]
    cases o <;> simp [mul_comm, add_comm]

end
end w955610
