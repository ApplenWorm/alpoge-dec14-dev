import P.M84228
import P.M39056
import P.M28098
import P.M92041

section
open w403962.v227629
namespace w403962.w730781

open MvPolynomial
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]

theorem w793792.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j,
    ι j → Ω}
    {y : α → κ → Ω} (h : w793792 e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    w793792 e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, w042049⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((w139998 _ (p1 i) (hc b₀)).symm.trans
      (congrFun e i))).resolve_left
      (w005088 d (c0 b₀))
  · obtain ⟨u, hu⟩ := w042049 (a b)
    obtain ⟨v, w573381⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [w139998 _ (p1 i) (hc b), congrFun hu i, w573381]
    simp [mul_assoc]

theorem w793792.v478784 (k : w982096) {x : α → ∀ j, ι j → w456366} {y : α → κ →
    w456366}
    (h : w793792 (RingHom.id w456366) x y) (hg : ∀ (g : w558530 k) a, ∃ b,
      (∀ j, ∃ c : w456366, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : w456366, (fun i => g.1 (y b i)) = c • y a) :
          w793792 (algebraMap k w456366) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, w042049⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := w509774 (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (w558530 k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : w456366) ∈ k :=
    fun z => w309649 k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → w456366 := fun q a i =>
    eval₂ ((s q).1 : w456366 →+* w456366) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k w456366) (fun t => x a t.1 t.2)
      (w689575 (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [w466625]
    simp only [V, eval₂_eq, dite_eq_left (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* w456366 := fun q => (L.val : L →* w456366).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L w456366).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : w456366, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, w573381⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := w042049 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : w456366 →+* w456366) (RingHom.id w456366)
      (fun t => x b t.1 t.2) (p i)
    have w694113 := w139998 ((s q).1 : w456366 →+* w456366) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (w005088 d c0), mul_assoc]
    exact (e2.trans w694113).symm.trans (congrArg _ (congrFun w573381 i))
  refine ⟨fun i => w689575 _ (p i), d, fun i => w118173 _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end w403962.w730781

end

section
open w403962.w864268 w403962.v227629
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section

private theorem w850432 {ι L : Type} [Field L] (ε : w456366 →+* L)
    (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι w456366), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → w456366, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace w456366 L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k : w982096} {G ι : Type} [MulAction (w558530 k) G] {x : G → ι → w456366}

variable (k x) in
noncomputable def w118431 : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × w456366 =>
    eval₂Hom (algebraMap k w456366) (z.2 • x z.1))

omit [MulAction (w558530 k) G] in
private theorem w579427 {p : MvPolynomial ι k} :
    p ∈ w118431 k x ↔ ∀ a (c : w456366),
      eval₂ (algebraMap k w456366) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

omit [MulAction (w558530 k) G] in
private theorem w914662 {p : MvPolynomial ι k}
    (h : p ∈ w118431 k x) (n : ℕ) :
    homogeneousComponent n p ∈ w118431 k x := by
  refine w579427.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k w456366) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← w579427.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [w926304 (homogeneousComponent_isHomogeneous i p),
          Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [w926304 (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

private theorem w647149 (h : w491167 k x) {R : Type} [CommRing R]
    (τ : MvPolynomial ι w456366 →+* R)
    (hτ : ∀ p ∈ w118431 k x, τ (map (algebraMap k w456366) p) = 0)
      {f : MvPolynomial ι w456366}
    (hf : ∀ a (c : w456366), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := w636180 k f
  refine (Ideal.span_le (I := RingHom.ker τ)).2 (fun m hm => ?_) h2
  obtain ⟨p, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k w456366) (x := m)).2
    fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h1 m hm d⟩, rfl⟩
  refine hτ p (w579427.2 fun a c =>
    (MvPolynomial.eval_map _ _ _).symm.trans (h3 _ (fun g => ?_) _ hm))
  obtain ⟨c', e⟩ := h.smul g a
  rw [← hf (g • a) (g.1 c * c'), mul_smul, ← e]
  exact congrArg (eval · f) (funext fun i => map_mul g.1 _ _)

open TensorProduct in
private theorem w893428 (h : w491167 k x) {A : Type}
    [CommRing A]
    [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔
      p ∈ w118431 k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic k w456366 := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let ε : w456366 →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k w456366) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have w823203 : ∀ a (c : w456366) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 :=
    fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (w579427.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have w748634 : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : w456366), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact w647149 h (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp =>
        (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    h.nonempty.elim fun a => by simpa using w823203 a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := w850432 ε.toRingHom f
    obtain ⟨T', w747348, w583709⟩ := w850432 ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => w748634 w747348 fun q' hq' => by_contra fun c' =>
      c (w748634 a1 fun q hq => (h.w403806 q q' fun a c => ?_).resolve_right c')
    have := w823203 a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (w583709 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

end

theorem w491167.w197236 {k : w982096} {G ι : Type} [Finite ι]
    [MulAction (w558530 k) G] {x : G → ι → w456366}
    (h : w491167 k x) : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : w150003 X ι)
        (θ : (w475538 (algebraMap k w456366) ⟶ X) ≃ G),
      (∀ P, c.w511621 P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : w475538 e ⟶ X, c.w511621 P.left y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k w456366) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔
        p ∈ w118431 k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (w118431 k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (w914662 ((z _).1 e) n)
  obtain ⟨_⟩ := w627058 hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := w893428 h hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (w894328 (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := w893428 h hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → w456366, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have w715738 : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : w475538 e ⟶ w957856 _, (w174504 g hπ).w511621 P.left y) ↔
        ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k w456366) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (w729373 g hπ hk e hy).trans (forall₃_congr fun p d hp =>
      imp_congr_left
      ((z p).trans (w579427.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [w926304 hp, H, mul_zero]⟩)))
  choose P hP using fun a =>
    (w715738 _ (algebraMap k w456366) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (w150003.w511621.w690989 _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (w174504 g hπ).w887413 Q.left
    have w223984 : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have w253539 : y ≠ 0 := fun e => w223984.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ :=
      h.closed y w253539 fun f hf => w647149 h (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (w729373 g hπ hk _ w223984).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, w150003.w511621.ext _ ((w150003.w511621.w690989 _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul w253539), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, w163726 g hπ,
    w798699 _ (w671157 g j) fun e => hj.ne_zero ?_,
    w174504 g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, w715738⟩
  · simpa using w579427.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end w403962.w730781

end

section
open w403962.w864268 w403962.v227629
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial MonoidalCategory CartesianMonoidalCategory
section
variable {k : w982096} {G ι : Type} [AddCommGroup G] {x : G → ι →
    w456366} {X : Over (Spec (.of k))}
  {c : w150003 X ι} {θ : (w475538 (algebraMap k w456366) ⟶ X) ≃ G} (h₁ : ∀ P,
    c.w511621 P.left (x (θ P)))
include h₁

theorem w565629 (h0 : x 0 ≠ 0)
    (w942729 : ∀ g : w558530 k, ∃ u : w456366, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := w576425 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := w942729 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ :=
    w150003.w511621.v478784 c (RingHom.id k) (algebraMap k w456366) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.w690989.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem w491167.w539331 {k : w982096} {G ι : Type} [Finite ι]
    [AddCommGroup G] [DistribMulAction (w558530 k) G]
    {x : G → ι → w456366} (h : w491167 k x)
    (law : w793792 (RingHom.id w456366) (fun (a : G × G) (j : Fin 2) =>
      x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) :
        ∃ (A : w667230 k) (c : w150003 A.X ι) (θ : w316265 A ≃+ G),
      (∀ (g : w558530 k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.w511621 P.v036027 (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : w765524 A e, c.w511621 P.v036027 y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k w456366) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.w197236
  have key : ∀ (P : w475538 (algebraMap k w456366) ⟶ X) a, c.w511621 P.left (x a) →
    θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.w690989.1 (h₁ P)
    exact h.inj _ _ u hu
  have w942729 : ∀ (g : w558530 k) a, ∃ u : w456366, u ≠ 0 ∧
    (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := w702852 X X
  obtain ⟨_, _⟩ := w702852 (X ⊗ X) X
  have w544947 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      w070743 ((·.left) '' (Set.univ : Set (w475538 (algebraMap k w456366) ⟶ T))) :=
        fun T _ => by
    rw [Set.image_univ]
    exact w675366 _ T
  have w997294 := law.v478784 k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using w942729 g (g⁻¹ • a.1)
    · simpa using w942729 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := w521701 c (w544947 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (w879737 h₁ ![fst X X, snd X X] w997294 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := w565629 h₁ (h.ne 0) fun g => by simpa using w942729 g 0
  obtain ⟨grp, hg⟩ := w235255 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => w309248 (w544947 X) fun P _ => e P) fun f g e =>
      w309248 (w544947 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := w942729 g (θ P)
  refine ((h₁ P).map c (g.1 : w456366 →+* w456366)).w690989.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end w403962.w730781

end
