import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w141886
open TensorProduct

variable {R S R₁ R₂ S₁ S₂ k l Ω : Type} [CommRing R] [CommRing S] [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
  [Field k] [Field l] [Field Ω]

theorem v939934 {q₁ : R →+* R₁} {q₂ : R →+* R₂} (h₁ : Function.Surjective q₁) (h₂ : Function.Surjective q₂)
    (h : RingHom.ker q₁ = RingHom.ker q₂) : ∃ e : R₁ ≃+* R₂, ∀ a, e (q₁ a) = q₂ a :=
  ⟨(RingHom.quotientKerEquivOfSurjective h₁).symm.trans ((Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective h₂)),
    fun a => by
      have : (RingHom.quotientKerEquivOfSurjective h₁).symm (q₁ a) = Ideal.Quotient.mk _ a := (RingEquiv.symm_apply_eq _).2 rfl
      rw [RingEquiv.trans_apply, this]; rfl⟩

theorem w322365 {η : R →+* S} {q₁ : R →+* R₁} {q₂ : R →+* R₂} {s₁ : S →+* S₁} {s₂ : S →+* S₂} (h₁ : Function.Surjective q₁)
    (h₂ : Function.Surjective q₂) (h : RingHom.ker q₁ = RingHom.ker q₂) (k₁ : Function.Surjective s₁) (k₂ : Function.Surjective s₂)
    (k : RingHom.ker s₁ = RingHom.ker s₂) : (∃ g : R₁ →+* S₁, g.Etale ∧ g.comp q₁ = s₁.comp η) →
      ∃ g : R₂ →+* S₂, g.Etale ∧ g.comp q₂ = s₂.comp η := by
  rintro ⟨g, a, b⟩
  obtain ⟨e, u⟩ := v939934 h₂ h₁ h.symm
  obtain ⟨e', v⟩ := v939934 k₁ k₂ k
  refine ⟨e'.toRingHom.comp (g.comp e.toRingHom), RingHom.Etale.respectsIso.1 _ e' (RingHom.Etale.respectsIso.2 g e a), ?_⟩
  ext x
  exact (congrArg e' ((congrArg g (u x)).trans (RingHom.congr_fun b x))).trans (v _)

theorem w860823 {f : R →+* R₁} {g : R₁ →+* S} (a : f.Etale) (b : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars R R₁ S

theorem w682756 (f : R →+* S) (x : R →+* k) (Q : Ideal S) [Q.IsPrime] (h : Q.comap f = RingHom.ker x) :
    ∃ (Ω : Type) (_ : Field Ω) (a : S →+* Ω) (b : k →+* Ω), a.comp f = b.comp x ∧ RingHom.ker a = Q := by
  let g : S →+* Q.ResidueField := algebraMap _ _
  have w320304 : RingHom.ker g = Q := Ideal.ker_algebraMap_residueField Q
  have := RingHom.ker_isPrime x
  have e : RingHom.ker x = RingHom.ker (g.comp f) := by rw [← RingHom.comap_ker, w320304, h]
  let : Algebra (R ⧸ RingHom.ker x) k := (RingHom.kerLift x).toAlgebra
  let : Algebra (R ⧸ RingHom.ker x) Q.ResidueField := (Ideal.Quotient.lift _ (g.comp f) fun a u => e.le u).toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (R ⧸ RingHom.ker x) Q.ResidueField k
    (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge) (RingHom.kerLift_injective x)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Q.ResidueField ⊗[R ⧸ RingHom.ker x] k)
  let := Ideal.Quotient.field M
  refine ⟨_, inferInstance, ((Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom).comp g,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom, ?_, ?_⟩
  · ext a
    exact congrArg (Ideal.Quotient.mk M) (RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (Ideal.Quotient.mk (RingHom.ker x) a))
  · rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), w320304]

theorem w397363 {f : R →+* S} (hf : f.Etale) (x : R →+* k) (a : S →+* Ω) (b : k →+* Ω) (h : a.comp f = b.comp x) :
    ∃ (K : Type) (_ : Field K) (i : k →+* K) (y : S →+* K) (c : K →+* Ω), i.Etale ∧ y.comp f = i.comp x ∧ c.comp y = a ∧
      c.comp i = b := by
  algebraize [f, x, b, b.comp x]
  let a' : S →ₐ[R] Ω := ⟨a, RingHom.congr_fun h⟩
  let w : k ⊗[R] S →ₐ[k] Ω := Algebra.TensorProduct.lift (Algebra.ofId k Ω) a' fun _ _ => .all _ _
  have := RingHom.ker_isPrime w.toRingHom
  have : Module.Finite k (k ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free _ _
  have : IsArtinianRing (k ⊗[R] S) := .of_finite k _
  have : (RingHom.ker w.toRingHom).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  let := Ideal.Quotient.field (RingHom.ker w.toRingHom)
  refine ⟨_, inferInstance, algebraMap k (_ ⧸ RingHom.ker w.toRingHom),
    (Ideal.Quotient.mk _).comp Algebra.TensorProduct.includeRight.toRingHom, RingHom.kerLift _, ?_, ?_, ?_, ?_⟩
  · exact RingHom.etale_algebraMap.2 ⟨.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  · ext r
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap r).symm
  · ext s
    change w (1 ⊗ₜ s) = a s
    simp [w, a']
  · ext c
    exact w.commutes c

theorem w206289 {f : R →+* S} (hf : f.Etale) (x : R →+* k) (Q : Ideal S) [Q.IsPrime] (h : Q.comap f = RingHom.ker x) :
    ∃ (K : Type) (_ : Field K) (i : k →+* K) (y : S →+* K), i.Etale ∧ y.comp f = i.comp x ∧ RingHom.ker y = Q := by
  obtain ⟨Ω, _, a, b, u, v⟩ := w682756 f x Q h
  obtain ⟨K, _, i, y, c, h1, h2, h3, -⟩ := w397363 hf x a b u
  exact ⟨K, _, i, y, h1, h2, by rw [← v, ← h3, RingHom.ker_comp_of_injective _ c.injective]⟩

theorem v224196 {f : k →+* l} (hf : f.Etale) {u : l} (hu : u ∉ f.range) : ∃ (K : Type) (_ : Field K) (i y : l →+* K), i.Etale ∧ y.Etale ∧
    y.comp f = i.comp f ∧ i u ≠ y u := by
  have : ∃ a b : l →+* AlgebraicClosure k, a.comp f = b.comp f ∧ b u ≠ a u := by
    algebraize [f]
    have : Algebra.IsSeparable k l := (Algebra.FormallyEtale.iff_isSeparable k l).1 inferInstance
    have c := Polynomial.card_rootSet_eq_natDegree (K := AlgebraicClosure k) (Algebra.IsSeparable.isSeparable k u) (IsAlgClosed.splits _)
    have d : 1 < (minpoly k u).natDegree := lt_of_le_of_ne (minpoly.natDegree_pos (Algebra.IsSeparable.isIntegral k u))
      fun e => hu (minpoly.natDegree_eq_one_iff.1 e.symm)
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ne⟩ := Fintype.one_lt_card_iff.1 (c ▸ d)
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hα hβ
    obtain ⟨a, rfl⟩ := hα
    obtain ⟨b, rfl⟩ := hβ
    exact ⟨b, a, b.comp_algebraMap.trans a.comp_algebraMap.symm, fun e => ne (Subtype.ext e)⟩
  obtain ⟨a, b, h, ne⟩ := this
  obtain ⟨K, _, i, y, c, h1, h2, h3, h4⟩ := w397363 hf f a b h
  exact ⟨K, _, i, y, h1, w860823 hf (h2 ▸ RingHom.Etale.stableUnderComposition f i hf h1), h2, fun e => ne (by
    rw [← h3, ← h4]; exact congrArg c e)⟩

theorem v467982 {π : R} (i : R →+* S) (c : IsPrecomplete (Ideal.span {π}) R) (h : IsHausdorff (Ideal.span {i π}) S) (M : Set S)
    (hM : ∀ u : M, ∃ a, ∃ v : M, u.1 = i a + i π * v) (u : M) : u.1 ∈ i.range := by
  choose a n e using hM
  have s : ∀ {A : Type} [CommRing A] (t x y : A) (j : ℕ), x ≡ y [SMOD (Ideal.span {t} ^ j • ⊤ : Submodule A A)] ↔ t ^ j ∣ x - y :=
    fun t x y j => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := c.prec (f := fun j => ∑ x ∈ Finset.range j, π ^ x * a (n^[x] u)) fun {x y} le => (s ..).2 (by
    rw [← dvd_neg, neg_sub, ← Finset.sum_Ico_eq_sub _ le]
    exact Finset.dvd_sum fun z hz => (pow_dvd_pow _ (Finset.mem_Ico.1 hz).1).mul_right _)
  have g : ∀ j, u.1 = i (∑ x ∈ Finset.range j, π ^ x * a (n^[x] u)) + i π ^ j * (n^[j] u).1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', map_add, map_mul, map_pow]
      linear_combination ih + i π ^ j * e (n^[j] u)
  refine ⟨L, (sub_eq_zero.1 (h.haus _ fun j => (s ..).2 ?_)).symm⟩
  obtain ⟨w, hw⟩ := (s ..).1 (hL j)
  have := congrArg i hw
  rw [map_sub, map_mul, map_pow] at this
  exact ⟨i w + (n^[j] u).1, by linear_combination g j + this⟩

theorem w250429 {η : R →+* S} {I : Ideal R} {J : Ideal S} {f : R ⧸ I →+* S ⧸ J} (hf : f.Etale)
    (c : f.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp η) (x : R →+* k) (Q : Ideal S) [Q.IsPrime]
    (h : Q.comap η = RingHom.ker x) (hI : I ≤ RingHom.ker x) (w513829 : J ≤ Q) :
    ∃ (K : Type) (_ : Field K) (i : k →+* K) (y : S →+* K), i.Etale ∧ y.comp η = i.comp x ∧ RingHom.ker y = Q := by
  obtain ⟨Ω, _, a, b, u, rfl⟩ := w682756 η x Q h
  obtain ⟨K, _, i, y, d, h1, h2, h3, -⟩ := w397363 hf (Ideal.Quotient.lift I x hI) (Ideal.Quotient.lift J a w513829) b
    (Ideal.Quotient.ringHom_ext (by rw [RingHom.comp_assoc, c]; exact u))
  refine ⟨K, _, i, y.comp (Ideal.Quotient.mk J), h1, by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, h2]; rfl, ?_⟩
  rw [← RingHom.ker_comp_of_injective _ d.injective, ← RingHom.comp_assoc, h3]; rfl

open Ideal (span)
def w925012 (p : ℕ) (η : R →+* S) : Prop := ∀ ⦃B K : Type⦄ [CommRing B] [CommRing K] (q : B →+* K), Function.Surjective q →
  RingHom.ker q = span {(p : B)} → IsAdicComplete (span {(p : B)}) B → ∀ (x : R →+* B) (y : S →+* K), y.comp η = q.comp x →
    ∃! y' : S →+* B, q.comp y' = y ∧ y'.comp η = x
variable {p : ℕ} {η : R →+* S}
theorem w038074 (h : ∀ (B : Type) [CommRing B], IsAdicComplete (span {(p : B)}) B → ∀ (x : R →+* B) (y : S →+* B ⧸ span {(p : B)}),
    y.comp η = (Ideal.Quotient.mk _).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk _).comp y' = y ∧ y'.comp η = x) : w925012 p η := by
  intro B K _ _ q s k c x y e
  obtain ⟨i, hi⟩ := v939934 s Ideal.Quotient.mk_surjective (k.trans Ideal.mk_ker.symm)
  obtain ⟨z, ⟨u, v⟩, w⟩ := h B c x (i.toRingHom.comp y) (RingHom.ext fun a => (congrArg i (RingHom.congr_fun e a)).trans (hi _))
  exact ⟨z, ⟨RingHom.ext fun a => i.injective ((hi (z a)).trans (RingHom.congr_fun u a)), v⟩, fun z' u => w z'
    ⟨RingHom.ext fun a => (hi (z' a)).symm.trans (congrArg i (RingHom.congr_fun u.1 a)), u.2⟩⟩

theorem v653279 (g : R →+* S) {a : R} (h : a ∈ span {(p : R)}) : g a ∈ span {(p : S)} :=
  Ideal.mem_span_singleton.2 (by simpa using map_dvd g (Ideal.mem_span_singleton.1 h))

theorem v034202 (hp : p.Prime) (l : w925012 p η) {q : S →+* k} (s : Function.Surjective q) (h : RingHom.ker q = span {(p : S)})
    (c : IsAdicComplete (span {(p : S)}) S) {φ : R →+* R} (hφ : ∀ a, φ a - a ^ p ∈ span {(p : R)}) :
    ∃ ψ : S →+* S, (∀ a, ψ a - a ^ p ∈ span {(p : S)}) ∧ ψ.comp η = η.comp φ := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast q p).symm.trans (h.ge (Ideal.mem_span_singleton_self _)))
  have : ExpChar k p := .prime hp
  obtain ⟨ψ, ⟨a, b⟩, -⟩ := l q s h c (η.comp φ) ((frobenius k p).comp q) (RingHom.ext fun a => by
    have : q _ = 0 := h.ge (v653279 η (hφ a))
    rw [map_sub, map_sub, map_pow, map_pow, sub_eq_zero] at this
    exact this.symm)
  exact ⟨ψ, fun x => h.le (by rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]; exact RingHom.congr_fun a x), b⟩

theorem w067924 (l : w925012 p η) (c : IsAdicComplete (span {(p : S₁)}) S₁) {ψ : S →+* S} {χ : S₁ →+* S₁} {γ : S →+* S₁}
    (hψ : ∀ a, ψ a - a ^ p ∈ span {(p : S)}) (hχ : ∀ a, χ a - a ^ p ∈ span {(p : S₁)})
    (h : (χ.comp γ).comp η = (γ.comp ψ).comp η) : χ.comp γ = γ.comp ψ :=
  (l _ Ideal.Quotient.mk_surjective Ideal.mk_ker c _ ((Ideal.Quotient.mk _).comp (γ.comp ψ)) rfl).unique
    ⟨RingHom.ext fun a => Ideal.Quotient.eq.2 (by simpa using sub_mem (hχ (γ a)) (v653279 γ (hψ a))), h⟩ ⟨rfl, rfl⟩

end w581521.w556393.w141886
