import P.M09752

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w934757
open MvPolynomial Set Function
open scoped TensorProduct
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k R κ τ : Type} [Field k] [CommRing R] [Algebra k R]

theorem w919289 {O : Type} [CommRing O] [Algebra O R] {z : κ → R} {𝔪 : Ideal O} {e : R} :
    e ∈ 𝔪 • (adjoin O (range z)).toSubmodule ↔ ∃ g, map (Ideal.Quotient.mk 𝔪) g = 0 ∧ aeval z g = e := by
  refine ⟨fun h => Submodule.smul_induction_on (p := fun e => ∃ g, map (Ideal.Quotient.mk 𝔪) g = 0 ∧ aeval z g = e) h
    (fun r a n b => (w471619.1 b).elim fun g w => ⟨C r * g, by
      rw [map_mul, map_C, Ideal.Quotient.eq_zero_iff_mem.2 a, C_0, zero_mul], by rw [map_mul, aeval_C, w, Algebra.smul_def]⟩)
    fun _ _ ⟨f, f1, f2⟩ ⟨g, g1, g2⟩ => ⟨f + g, by rw [map_add, f1, g1, add_zero], by rw [map_add, f2, g2]⟩, ?_⟩
  rintro ⟨g, h, rfl⟩
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← coeff_map, h, v925346]))
    (prod_mem (S := adjoin O (range z)) fun i _ => pow_mem (subset_adjoin (mem_range_self i)) _)
theorem w998765 {O : Type} [CommRing O] [Algebra O R] {B : Subalgebra O R} {𝔪 : Ideal O} {b e : R} (h : b ∈ B)
    (u : e ∈ 𝔪 • B.toSubmodule) : b * e ∈ 𝔪 • B.toSubmodule :=
  Submodule.smul_induction_on (p := fun e => b * e ∈ 𝔪 • B.toSubmodule) u (fun r a n c => by
    rw [mul_smul_comm]; exact Submodule.smul_mem_smul a (B.mul_mem h c)) fun x y c d => by
      rw [mul_add]; exact add_mem c d
theorem v236714 {A P P' : Type} [CommRing A] [CommRing P] [CommRing P'] {α : P' →+* P} (i : Injective α) (f : A →+* P)
    (h : ∀ a, f a ∈ α.range) : ∃ j : A →+* P', ∀ a, α (j a) = f a := by
  choose j hj using h
  exact ⟨⟨⟨⟨j, i (by simp [hj])⟩, fun a b => i (by simp [hj])⟩, i (by simp [hj]), fun a b => i (by simp [hj])⟩, hj⟩

variable [Finite κ] [Finite τ]
theorem v375454 (z : κ → R) {D : R} (hD : D ∈ adjoin k (range z)) : ∀ᶠ O : Subring k in v869863 k, ∀ c ∈ adjoin k (range z),
    D * c ∈ adjoin O (range z) → ∃ c' ∈ adjoin O (range z), D * c = D * c' := by
  obtain ⟨S, -, h1, h2⟩ := v989340 z hD
  refine h2.mono fun O h c u v => (h.2 _ v).imp fun c' w => ⟨w.1, sub_eq_zero.1 ?_⟩
  rw [← mul_sub] at w ⊢
  exact h1 _ (sub_mem u (w750255 w.1)) (Submodule.span_subset_span O k S w.2)
theorem v467982 {P : Type} [CommRing P] [Algebra k P] [Algebra P R] [IsScalarTower k P R] (x : τ → P) (z : κ → R)
    (hx : ∀ a, a ∈ adjoin k (range x)) (hz : ∀ a, a ∈ adjoin k (range z)) (A₀ : Subalgebra ℤ P) (B₀ : Type) [CommRing B₀]
    [Algebra A₀ B₀] (fg : A₀.FG) [Module.Flat A₀ B₀] [w785716 : Algebra.FiniteType A₀ B₀] (e : R ≃ₐ[P] P ⊗[A₀] B₀) :
    ∀ᶠ O : Subring k in v869863 k, ∀ (P' R' : Type) [CommRing P'] [CommRing R'] [Algebra P' R'] (α : P' →+* P) (β : R' →+* R),
      Injective α → Injective β → (∀ a, a ∈ α.range ↔ a ∈ adjoin O (range x)) →
      (∀ a, a ∈ β.range ↔ a ∈ adjoin O (range z)) → (∀ a, β (algebraMap P' R' a) = algebraMap P R (α a)) →
        ∃ _ : Algebra A₀ P', Nonempty (P' ⊗[A₀] B₀ ≃ₐ[P'] R') := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨t, ht⟩ := w785716.out
  obtain ⟨b, w747348⟩ : ∃ b : B₀ →+* R, ∀ p y, e.symm (p ⊗ₜ y) = algebraMap P R p * b y :=
    ⟨e.symm.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, fun p y => by
      rw [← e.symm.commutes, ← mul_one p, ← one_mul y, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one, one_mul]
      rfl⟩
  have w583709 : ∀ a : A₀, b (algebraMap A₀ B₀ a) = algebraMap P R a := fun a => by
    have := w747348 1 (algebraMap A₀ B₀ a)
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply, w747348] at this
    simpa using this.symm
  have y : ∀ a, a ∈ adjoin k (range (Sum.elim (fun i => algebraMap P R (x i)) b)) := fun a => by
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ u v => rw [map_add]; exact add_mem u v
    | tmul p y =>
      rw [w747348]
      have g := fun j => subset_adjoin (R := k) (mem_range_self (f := Sum.elim (fun i => algebraMap P R (x i)) b) j)
      refine mul_mem ?_ (g (.inr y))
      exact (Subalgebra.mem_comap _ (IsScalarTower.toAlgHom k P R) p).1
        (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap _ _ _).2 (g (.inl i))) (hx p))
  refine ((((eventually_all_finset s).2 fun a _ => w604303 (hx a)).and ((eventually_all_finset t).2 fun a _ =>
    w604303 (hz (b a)))).and (eventually_all.2 fun i => w604303 (y (z i)))).mono
      fun O ⟨⟨h1, h2⟩, h3⟩ P' R' _ _ _ α β w430405 w205191 rα rβ c => ?_
  obtain ⟨j, hj⟩ := v236714 w430405 A₀.val.toRingHom fun a => adjoin_le (S := subalgebraOfSubring α.range)
    (fun a u => (rα a).2 (h1 a u)) (hs.ge a.2)
  obtain ⟨b', hb⟩ := v236714 w205191 b fun a => by
    induction ht.ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
    | mem x u => exact (rβ _).2 (h2 x u)
    | algebraMap r => exact ⟨_, (c (j r)).trans ((congrArg _ (hj r)).trans (w583709 r).symm)⟩
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
  let := j.toAlgebra
  let := ((algebraMap P' R').comp j).toAlgebra
  have : IsScalarTower A₀ P' R' := .of_algebraMap_eq fun _ => rfl
  let ψ : P' ⊗[A₀] B₀ →ₐ[P'] R' := Algebra.TensorProduct.lift (Algebra.ofId P' R') ⟨b', fun a => w205191 ((hb _).trans
    ((w583709 a).trans ((c (j a)).trans (congrArg _ (hj a))).symm))⟩ fun _ _ => .all _ _
  have p1 : ∀ p y, β (ψ (p ⊗ₜ y)) = algebraMap P R (α p) * b y := fun p y =>
    (map_mul β (algebraMap P' R' p) (b' y)).trans (congrArg₂ (· * ·) (c p) (hb y))
  have p2 : ∀ w, β (ψ w) = e.symm ((AlgHom.toLinearMap ⟨α, hj⟩).rTensor B₀ w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ u v => simp only [map_add, u, v]
    | tmul p y => exact (p1 p y).trans (w747348 _ y).symm
  refine ⟨_, ⟨.ofBijective ψ ⟨fun w w' u => Module.Flat.rTensor_preserves_injective_linearMap (M := B₀) _ w430405
    (e.symm.injective ((p2 w).symm.trans ((congrArg β u).trans (p2 w')))), fun r => ?_⟩⟩⟩
  have q : ∀ p, p ∈ adjoin O (range x) → algebraMap P R p ∈ (β.comp ψ.toRingHom).range := fun p u =>
    ((rα p).2 u).elim fun p' v => ⟨p' ⊗ₜ 1, (p1 p' 1).trans (by rw [v, map_one, mul_one])⟩
  have : ∀ a ∈ adjoin O (range (Sum.elim (fun i => algebraMap P R (x i)) b)), a ∈ (β.comp ψ.toRingHom).range := fun a u => by
    induction u using Algebra.adjoin_induction with
    | mem _ u =>
      obtain ⟨i | y, rfl⟩ := u
      exacts [q _ (subset_adjoin ⟨i, rfl⟩), ⟨1 ⊗ₜ y, (p1 1 y).trans (by simp)⟩]
    | algebraMap r =>
      rw [show algebraMap O R r = algebraMap P R (algebraMap O P r) from IsScalarTower.algebraMap_apply k P R r.1]
      exact q _ (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  exact (this _ (adjoin_le (range_subset_iff.2 h3) ((rβ _).1 ⟨r, rfl⟩))).imp fun w u => w205191 u
theorem w204239 {P : Type} [CommRing P] [Algebra k P] (g : P →ₐ[k] R) (x : τ → P) (z : κ → R)
    (hx : ∀ a, a ∈ adjoin k (range x)) (hz : ∀ a, a ∈ adjoin k (range z)) :
    ∀ᶠ O : Subring k in v869863 k, ∀ (P' R' : Type) [CommRing P'] [CommRing R'] (f : P' →+* R') (α : P' →+* P) (β : R' →+* R),
      Injective α → Injective β → (∀ a, a ∈ α.range ↔ a ∈ adjoin O (range x)) →
      (∀ a, a ∈ β.range ↔ a ∈ adjoin O (range z)) → (∀ a, β (f a) = g (α a)) →
        (g.toRingHom.Etale → f.Etale) ∧ (g.toRingHom.Smooth → f.Smooth) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k P R := .of_algebraMap_eq fun a => (g.commutes a).symm
  by_cases h : Algebra.Etale P R
  · obtain ⟨A₀, B₀, _, _, fg, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ P R
    refine (v467982 x z hx hz A₀ B₀ fg e).mono fun O u P' R' _ _ f α β a b c d w => ?_
    let := f.toAlgebra
    obtain ⟨_, ⟨e'⟩⟩ := u P' R' α β a b c d w
    have := Algebra.Etale.of_equiv e'
    exact ⟨fun _ => this, fun _ => (inferInstance : Algebra.Smooth P' R')⟩
  by_cases h' : Algebra.Smooth P R
  · obtain ⟨A₀, B₀, _, _, fg, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ P R
    refine (v467982 x z hx hz A₀ B₀ fg e).mono fun O u P' R' _ _ f α β a b c d w => ?_
    let := f.toAlgebra
    obtain ⟨_, ⟨e'⟩⟩ := u P' R' α β a b c d w
    exact ⟨fun v => (h v).elim, fun _ => Algebra.Smooth.of_equiv e'⟩
  exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun v => (h v).elim, fun v => (h' v).elim⟩

variable [IsAlgClosed k]
theorem hyp (y : τ → R) {μ : MvPolynomial τ k} (h : Irreducible μ) (hk : ∀ f, aeval y f = 0 ↔ μ ∣ f) :
    ∀ᶠ O : Subring k in v869863 k, ∀ 𝔪 : Ideal O, 𝔪.IsMaximal → ∀ a ∈ adjoin O (range y), ∀ b ∈ adjoin O (range y),
      a * b ∈ 𝔪 • (adjoin O (range y)).toSubmodule →
        a ∈ 𝔪 • (adjoin O (range y)).toSubmodule ∨ b ∈ 𝔪 • (adjoin O (range y)).toSubmodule := by
  have t : ∀ f : MvPolynomial τ k, f ∈ adjoin k (range X) := fun f => w471619.2 ⟨f, aeval_X_left_apply f⟩
  refine ((w403806 h).and (v375454 X (t μ))).mono fun O ⟨⟨ν, e, i⟩, d⟩ 𝔪 _ a u b v => ?_
  have m : ∀ f : MvPolynomial τ O, aeval X f = map O.subtype f := fun f => (w191094 O X f).symm.trans (aeval_X_left_apply _)
  have key : ∀ f : MvPolynomial τ O, aeval y f ∈ 𝔪 • (adjoin O (range y)).toSubmodule ↔
      map (Ideal.Quotient.mk 𝔪) ν ∣ map (Ideal.Quotient.mk 𝔪) f := fun f => by
    refine w919289.trans ⟨fun ⟨g, g1, g2⟩ => ?_, fun ⟨c, w⟩ => ?_⟩
    · obtain ⟨c, w⟩ := (hk (map O.subtype (f - g))).1 (by rw [w191094, map_sub, g2, sub_self])
      obtain ⟨_, c1, c2⟩ := d c (t c) (w471619.2 ⟨_, (m _).trans w⟩)
      obtain ⟨c', rfl⟩ := w471619.1 c1
      rw [c2, m, ← e, ← map_mul] at w
      exact ⟨map _ c', by rw [← map_mul, ← map_injective _ O.subtype_injective w, map_sub, g1, sub_zero]⟩
    · obtain ⟨c, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective c
      exact ⟨f - ν * c, by rw [map_sub, map_mul, w, sub_self], by
        rw [map_sub, map_mul, ← w191094 O y ν, e, (hk μ).2 dvd_rfl, zero_mul, sub_zero]⟩
  obtain ⟨a, rfl⟩ := w471619.1 u
  obtain ⟨b, rfl⟩ := w471619.1 v
  let := Ideal.Quotient.field 𝔪
  rw [← map_mul, key, key, key, map_mul]
  exact (i _ (Ideal.Quotient.mk 𝔪)).prime.dvd_or_dvd
variable [IsDomain R]
theorem v749107 (z : κ → R) {P : MvPolynomial κ k} (h : aeval z P ≠ 0) :
    ∃ w : κ → k, eval w P ≠ 0 ∧ ∀ Q, aeval z Q = 0 → eval w Q = 0 := by
  have := RingHom.ker_isPrime (aeval (R := k) z)
  by_contra n
  exact h ((IsPrime.vanishingIdeal_zeroLocus (K := k) (RingHom.ker (aeval (R := k) z))).le
    fun w u => by_contra fun v => n ⟨w, v, u⟩)
theorem v558972 (z : κ → R) {D : R} (hD : D ∈ adjoin k (range z)) (w109557 : D ≠ 0) : ∀ᶠ O : Subring k in v869863 k,
    ∀ 𝔪 : Ideal O, 𝔪 ≠ ⊤ → D ∉ 𝔪 • (adjoin O (range z)).toSubmodule := by
  obtain ⟨P, rfl⟩ := w471619.1 hD
  obtain ⟨w, w247127, w187560⟩ := v749107 z w109557
  refine ((w047497 (eval w P)⁻¹).and (eventually_all.2 fun i => w047497 (w i))).mono fun O ⟨a, b⟩ 𝔪 n u => n ?_
  obtain ⟨g, g1, g2⟩ := w919289.1 u
  have := w187560 (map O.subtype g - P) (by rw [map_sub, w191094, g2, sub_self])
  refine 𝔪.eq_top_of_isUnit_mem (x := eval (fun i => ⟨w i, b i⟩) g) (Ideal.Quotient.eq_zero_iff_mem.1 (by
    rw [map_eval, g1, map_zero])) (.of_mul_eq_one ⟨_, a⟩ (O.subtype_injective ?_))
  rw [map_mul, map_eval]
  exact (congrArg (· * _) (sub_eq_zero.1 ((map_sub _ _ _).symm.trans this))).trans (mul_inv_cancel₀ w247127)
theorem w844389 (y : τ → R) (z : κ → R) {μ : MvPolynomial τ k} (h : Irreducible μ) (hk : ∀ f, aeval y f = 0 ↔ μ ∣ f)
    (hy : ∀ i, y i ∈ adjoin k (range z)) {D : R} (hD : D ∈ adjoin k (range y)) (w109557 : D ≠ 0)
    (hz : ∀ i, D * z i ∈ adjoin k (range y)) :
    ∀ᶠ O : Subring k in v869863 k, ∀ 𝔪 : Ideal O, 𝔪.IsMaximal → ∀ a ∈ adjoin O (range z), ∀ b ∈ adjoin O (range z),
      a * b ∈ 𝔪 • (adjoin O (range z)).toSubmodule →
        a ∈ 𝔪 • (adjoin O (range z)).toSubmodule ∨ b ∈ 𝔪 • (adjoin O (range z)).toSubmodule := by
  refine (((hyp y h hk).and (v675756 z (adjoin_le (range_subset_iff.2 hy) hD) w109557)).and ((w604303 hD).and
    ((eventually_all.2 fun i => w604303 (hy i)).and (eventually_all.2 fun i => w604303 (hz i))))).mono
      fun O ⟨⟨h1, h2⟩, h3, h4, h5⟩ 𝔪 m a u b v w => ?_
  have le : adjoin O (range y) ≤ adjoin O (range z) := adjoin_le (range_subset_iff.2 h4)
  have p1 : ∀ a ∈ adjoin O (range z), ∃ N, D ^ N * a ∈ adjoin O (range y) := fun a u => by
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact u.elim fun i e => ⟨1, by rw [pow_one, ← e]; exact h5 i⟩
    | algebraMap r => exact ⟨0, mul_mem (pow_mem h3 _) (Subalgebra.algebraMap_mem _ r)⟩
    | add _ _ _ _ u v =>
      exact u.elim fun M u => v.elim fun N v => ⟨M + N, by
        convert add_mem (mul_mem (pow_mem h3 N) u) (mul_mem (pow_mem h3 M) v) using 1; ring⟩
    | mul _ _ _ _ u v => exact u.elim fun M u => v.elim fun N v => ⟨M + N, by convert mul_mem u v using 1; ring⟩
  have p2 : ∀ N, ∀ a ∈ adjoin O (range z), D ^ N * a ∈ 𝔪 • (adjoin O (range z)).toSubmodule →
      a ∈ 𝔪 • (adjoin O (range z)).toSubmodule := fun N a u => by
    induction N with
    | zero => simp
    | succ N ih => exact fun t => ih (h2 𝔪 _ (mul_mem (pow_mem (le h3) N) u) (by rwa [← mul_assoc, ← pow_succ']))
  obtain ⟨N, t⟩ := Submodule.smul_induction_on (p := fun e => ∃ N, D ^ N * e ∈ 𝔪 • (adjoin O (range y)).toSubmodule) w
    (fun r c n d => (p1 n d).imp fun N t => by rw [mul_smul_comm]; exact Submodule.smul_mem_smul c t)
    fun _ _ ⟨M, u⟩ ⟨N, v⟩ => ⟨M + N, by
      convert add_mem (w998765 (pow_mem h3 N) u) (w998765 (pow_mem h3 M) v) using 1; ring⟩
  obtain ⟨M, u'⟩ := p1 a u
  obtain ⟨L, v'⟩ := p1 b v
  exact (h1 𝔪 m (D ^ (N + M) * a) (by rw [pow_add, mul_assoc]; exact mul_mem (pow_mem h3 N) u') _ v' (by
    convert w998765 (pow_mem h3 (M + L)) t using 1; ring)).imp (fun t => p2 _ a u (Submodule.smul_mono le_rfl le t))
      fun t => p2 _ b v (Submodule.smul_mono le_rfl le t)

end w581521.w934757
