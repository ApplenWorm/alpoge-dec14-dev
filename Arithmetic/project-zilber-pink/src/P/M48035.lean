import P.M49032

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w934757
open MvPolynomial Set Function
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k R Ω κ τ : Type} [Field k] [CommRing R] [Algebra k R] [Field Ω] [CharZero Ω]

theorem w395834 (O : Subring k) (S : Set R) (f : R) :
    f ∈ Submodule.span (O.map (algebraMap k R)) S ↔ f ∈ Submodule.span O S := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> induction h using Submodule.span_induction with
  | mem _ u => exact Submodule.subset_span u
  | zero => exact zero_mem _
  | add _ _ _ _ u v => exact add_mem u v
  | smul a x _ u => first
    | obtain ⟨_, b, w, rfl⟩ := a
      exact (congrArg (· ∈ _) (Algebra.smul_def b x)).mp (Submodule.smul_mem _ (⟨b, w⟩ : O) u)
    | exact (congrArg (· ∈ _) (Algebra.smul_def a.1 x)).mpr
        (Submodule.smul_mem _ (⟨_, a.1, a.2, rfl⟩ : O.map (algebraMap k R)) u)
theorem v957874 [Nontrivial R] {O : Subring k} (o : IsField O) {S s : Set R} (h : LinearIndepOn k id S) (u : s ⊆ Submodule.span O S)
    (v : LinearIndepOn (O.map (algebraMap k R)) id s) : LinearIndepOn k id s := by
  have : Module.Free O k := by
    let := o.toField
    exact Module.Free.of_divisionRing O k
  refine linearIndepOn_iff'.2 fun t g w e i hi => (Module.forall_dual_apply_eq_zero_iff O (g i)).1 fun φ => ?_
  let b := Module.Basis.extend h
  let Φ := Finsupp.linearCombination O b ∘ₗ Finsupp.mapRange.linearMap φ ∘ₗ b.repr.toLinearMap.restrictScalars O
  have p : ∀ y ∈ Submodule.span O S, ∀ c : k, Φ (c • y) = φ c • y := fun y a c => by
    induction a using Submodule.span_induction with
    | mem y a =>
      rw [show y = b ⟨y, h.subset_extend _ a⟩ from (Module.Basis.extend_apply_self h ⟨y, _⟩).symm]
      simp [Φ]
    | zero => simp
    | add _ _ _ _ a b => rw [smul_add, map_add, a, b, smul_add]
    | smul a _ _ b => rw [smul_comm, map_smul, b, smul_comm]
  exact Subtype.ext ((map_eq_zero _).1 (congrArg Subtype.val (linearIndepOn_iff'.1 v t
    (fun j => ⟨_, (φ (g j)).1, (φ (g j)).2, rfl⟩) w (by
      rw [← map_zero Φ, ← e, map_sum]
      exact Finset.sum_congr rfl fun j a => ((p j (u (w a)) _).trans (Algebra.smul_def (φ (g j)).1 j)).symm) i hi)))
theorem w320139 (v : R →+* Ω) (j : Injective v) {x : τ → R} (h : AlgebraicIndependent k x) {y : R}
    (kill : ∀ D, w132905 (RingHom.id Ω) D → (∀ b, D (v (x b)) = 0) → D (v y) = 0) : IsAlgebraic (adjoin k (range x)) y :=
  by_contra fun n => by
    obtain ⟨ψ, e⟩ := w132905.hom (i := v.comp (aeval (R := k) fun o : Option τ => o.elim y x).toRingHom)
      (δ := fun p => v (aeval (fun o : Option τ => o.elim y x) (pderiv none p)))
      ⟨by simp, fun a b => by simp [mul_comm]⟩
    obtain ⟨D, d1, d2⟩ := w974392 (i := v.comp (aeval (R := k) fun o : Option τ => o.elim y x).toRingHom) (j.comp
      (algebraicIndependent_iff_injective_aeval.1 ((h.option_iff_transcendental y).2 n))) ψ fun a => (e a).1
    have := kill D d1 fun b => by simpa [e] using d2 (X (some b))
    simpa [e, this] using d2 (X none)
theorem triv {P L : Type} [CommRing P] [CommRing L] [Subsingleton L] (f : P →+* L) : f.Etale := by
  let := f.toAlgebra
  have := IsLocalization.Away.mk (S := L) (0 : P) (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩)
    fun _ _ _ => ⟨1, by simp⟩
  exact Algebra.Etale.of_isLocalizationAway (0 : P)
variable [Algebra k Ω] [Finite κ] [Finite τ] [DecidableEq τ]
theorem w824321 (x : τ → Ω) (w : κ → Ω) (hx : ∀ b, x b ∈ adjoin k (range w)) (D : τ → Ω → Ω)
    (h1 : ∀ b, w132905 (RingHom.id Ω) (D b)) (h2 : ∀ b c, D b (algebraMap k Ω c) = 0)
    (h3 : ∀ b c, D b (x c) = if c = b then 1 else 0) (h4 : ∀ b j, D b (w j) ∈ adjoin k (range w))
    (kill : ∀ D, w132905 (RingHom.id Ω) D → (∀ b, D (x b) = 0) → ∀ j, D (w j) = 0) : ∀ᶠ O : Subring k in v869863 k,
      ∀ (O' L : Type) [CommRing O'] [CommRing L] (f : MvPolynomial τ O' →+* L) (α : O' →+* k) (β : L →+* Ω),
        Injective α → Injective β → (∀ a, a ∈ α.range ↔ a ∈ O) → (∀ a, a ∈ β.range ↔ a ∈ adjoin O (range w)) →
          (∀ a, β (f (C a)) = algebraMap k Ω (α a)) → (∀ b, β (f (X b)) = x b) → f.Etale := by
  have := (algebraMap k Ω).charZero
  have p : ∀ b, ∀ a ∈ adjoin k (range w), D b a ∈ adjoin k (range w) := fun b a u => by
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact u.elim fun j e => e ▸ h4 b j
    | algebraMap c => exact (h2 b c).symm ▸ zero_mem _
    | add _ _ _ _ u v => exact ((h1 b).1 _ _).symm ▸ add_mem u v
    | mul _ _ s t u v => exact ((h1 b).2 _ _).symm ▸ add_mem (mul_mem s v) (mul_mem u t)
  let z : κ → adjoin k (range w) := fun j => ⟨w j, subset_adjoin ⟨j, rfl⟩⟩
  have q : ∀ f : MvPolynomial κ k, (aeval z f).1 = aeval w f := comp_aeval_apply z (Subalgebra.val _)
  have hz : ∀ a, a ∈ adjoin k (range z) := fun a => w471619.2 ((w471619.1 a.2).imp fun f e => Subtype.ext ((q f).trans e))
  have d1 : ∀ b, w132905 (RingHom.id (adjoin k (range w))) fun a => ⟨_, p b a.1 a.2⟩ := fun b =>
    ⟨fun _ _ => Subtype.ext ((h1 b).1 _ _), fun _ _ => Subtype.ext ((h1 b).2 _ _)⟩
  have d2 := fun b => (d1 b).v481252 (fun c => Subtype.ext (h2 b c)) (fun c => ⟨x c, hx c⟩) (b := b) fun c => Subtype.ext (by
    simp only [h3, pderiv_X, Pi.single_apply]
    split_ifs <;> simp)
  have e := w028737 _ z hz (fun j => w320139 (Subalgebra.val _).toRingHom Subtype.val_injective
    (w495463 (fun b a => ⟨_, p b a.1 a.2⟩) (fun b => (d1 b).v665726) d2) fun D a b => kill D a b j)
    (fun b a => ⟨_, p b a.1 a.2⟩) d1 d2
  refine (w204239 (aeval fun c => (⟨x c, hx c⟩ : adjoin k (range w))) X z (fun f => w471619.2 ⟨f, aeval_X_left_apply f⟩) hz).mono
    fun O u O' L _ _ f α β w430405 w205191 rα rβ c1 c2 => ?_
  obtain ⟨β', hβ⟩ := v236714 (α := (adjoin k (range w)).val.toRingHom) Subtype.val_injective β
    fun a => ⟨⟨_, w750255 ((rβ _).1 ⟨a, rfl⟩)⟩, rfl⟩
  obtain ⟨j, hj⟩ := v236714 O.subtype_injective α fun a => ⟨⟨_, (rα _).1 ⟨a, rfl⟩⟩, rfl⟩
  have m : ∀ g, aeval X (map j g) = map (σ := τ) α g := fun g => by
    rw [← w191094, aeval_X_left_apply, map_map, show O.subtype.comp j = α from RingHom.ext hj]
  refine (u _ L f (map α) β' (map_injective α w430405) (fun a b e => w205191 (by rw [← hβ, e, hβ])) (fun a => Iff.trans
    ⟨fun ⟨g, e⟩ => ⟨_, (m g).trans e⟩, fun ⟨g, e⟩ => (map_surjective j (fun c => ((rα c.1).2 c.2).imp fun a e =>
      Subtype.ext ((hj a).trans e)) g).imp fun g' e' => by rw [← m, e', e]⟩ w471619.symm) (fun a => ?_) fun a => Subtype.ext
      ((hβ _).trans ?_)).1 e
  · rw [w471619, show (∃ f : MvPolynomial κ O, aeval z f = a) ↔ ∃ f : MvPolynomial κ O, aeval w f = a.1 from
      exists_congr fun f => by rw [Subtype.ext_iff, ← w191094, q, w191094], ← w471619, ← rβ]
    exact exists_congr fun b => by rw [Subtype.ext_iff, ← hβ]; rfl
  · induction a using MvPolynomial.induction_on with
    | C a => simp [c1]
    | add _ _ u v => simp only [map_add, u, v, AddMemClass.coe_add]
    | mul_X _ b u => simp only [map_mul, u, c2, map_X, aeval_X, MulMemClass.coe_mul]
omit [CharZero Ω] [Finite κ] in
theorem v807956 (v : R →ₐ[k] Ω) (j : Injective v) (z : κ → R) {O : Subring k} {A : Subring R}
    (h : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (a : A) (a0 : a.1 ≠ 0) (L : Type) [CommRing L] [Algebra A L]
    [IsLocalization.Away a L] : ∃ β : L →+* Ω, Injective β ∧ (∀ f : A, β (algebraMap A L f) = v f) ∧
      ∀ b, b ∈ β.range ↔ b ∈ adjoin O (range fun o : Option κ => o.elim (v a)⁻¹ fun i => v (z i)) := by
  have n : v a ≠ 0 := (map_ne_zero_iff v j).2 a0
  obtain ⟨β, e⟩ : ∃ β : L →+* Ω, ∀ f : A, β (algebraMap A L f) = v f :=
    ⟨_, IsLocalization.Away.lift_eq (g := v.toRingHom.comp A.subtype) a n.isUnit⟩
  have g := fun o => subset_adjoin (R := O) (mem_range_self (f := fun o : Option κ => o.elim (v a)⁻¹ fun i => v (z i)) o)
  have s : ∀ y, ∃ (l : ℕ) (f : A), y * algebraMap A L a ^ l = algebraMap A L f ∧ β y = v f * (v a)⁻¹ ^ l := fun y =>
    (IsLocalization.Away.surj a y).imp fun l u => u.imp fun f u => ⟨u, by
      rw [← e f, ← u, map_mul, map_pow, e, mul_assoc, ← mul_pow, mul_inv_cancel₀ n, one_pow, mul_one]⟩
  refine ⟨β, (injective_iff_map_eq_zero _).2 fun y u => ?_, e, fun b => ⟨?_, fun u => ?_⟩⟩
  · obtain ⟨l, f, s1, s2⟩ := s y
    rw [show f = 0 from Subtype.ext ((map_eq_zero_iff v j).1 ((mul_eq_zero_iff_right (pow_ne_zero l (inv_ne_zero n))).1
      (s2.symm.trans u))), map_zero] at s1
    exact ((IsLocalization.Away.algebraMap_isUnit a).pow l).mul_left_eq_zero.1 s1
  · rintro ⟨y, rfl⟩
    obtain ⟨l, f, -, s2⟩ := s y
    rw [s2]
    refine mul_mem ?_ (pow_mem (g none) l)
    exact (Subalgebra.mem_comap _ (v.restrictScalars O) f.1).1
      (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap _ _ _).2 (g (some i))) ((h _).1 f.2))
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | i, rfl⟩ := u
    · exact ⟨IsLocalization.Away.invSelf a, eq_inv_of_mul_eq_one_right (by
        rw [← e, ← map_mul, IsLocalization.Away.mul_invSelf, map_one])⟩
    · exact ⟨_, e ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩⟩
  | algebraMap c => exact ⟨_, (e ⟨_, (h _).2 (Subalgebra.algebraMap_mem _ c)⟩).trans (v.commutes c.1)⟩
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

end w581521.w934757
