import Mathlib

set_option autoImplicit false
namespace w803620.w695254
open Polynomial

theorem w059785 {R A S : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Field S] (α : R →+* A) (φ : A →+* S)
    (inj : Function.Injective (φ.comp α)) (d : A →+ S) (lb : ∀ a b, d (a * b) = φ a * d b + φ b * d a)
    (h0 : ∀ r, d (α r) = 0) (hk : ∀ a, φ a = 0 → d a = 0) (f : A) (p : R[X]) (p0 : p ≠ 0)
    (hp : p.eval₂ (φ.comp α) (φ f) = 0) : d f = 0 := by
  have ev : ∀ q : R[X], d (q.eval₂ α f) = (derivative q).eval₂ (φ.comp α) (φ f) * d f := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simp [h0]
    | add p q a b => simp only [eval₂_add, map_add, add_mul, a, b]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, eval₂_mul_X, lb, ih, derivative_mul (g := X), derivative_X, mul_one, eval₂_add, eval₂_mul_X,
        hom_eval₂]
      ring
  by_contra n
  refine p0 ?_
  clear p0
  induction e : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    have z : (derivative p).eval₂ (φ.comp α) (φ f) = 0 :=
      (mul_eq_zero.1 ((ev p).symm.trans (hk _ ((hom_eval₂ p α φ f).trans hp)))).resolve_right n
    have o : p.natDegree = 0 := by_contra fun o => o (derivative_eq_zero.1 (ih _ (e ▸ natDegree_derivative_lt o) _ z rfl))
    rw [eq_C_of_natDegree_eq_zero o] at hp ⊢
    rw [eval₂_C] at hp
    rw [inj (hp.trans (map_zero _).symm), C_0]

theorem w996354 {k A S κ : Type} [Field k] [CharZero k] [CommRing A] [Field S] [Algebra k S] (c : k →+* A) (z : κ → A)
    (φ : A →+* S) (w : κ → S) (hw : IsTranscendenceBasis k w) (hc : ∀ a, φ (c a) = algebraMap k S a) (hz : ∀ j, φ (z j) = w j)
    (d : A →+ S) (lb : ∀ a b, d (a * b) = φ a * d b + φ b * d a) (h0 : ∀ a, d (c a) = 0) (h1 : ∀ j, d (z j) = 0)
    (hk : ∀ a, φ a = 0 → d a = 0) (f : A) : d f = 0 := by
  have : CharZero (Algebra.adjoin k (Set.range w)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let α : Algebra.adjoin k (Set.range w) →+* A := (MvPolynomial.eval₂Hom c z).comp hw.1.aevalEquiv.symm.toRingEquiv.toRingHom
  have e : ∀ P, α (hw.1.aevalEquiv P) = MvPolynomial.eval₂Hom c z P := fun P =>
    congrArg (MvPolynomial.eval₂Hom c z) (hw.1.aevalEquiv.symm_apply_apply P)
  have e1 : φ.comp α = algebraMap _ S := RingHom.ext fun r => by
    obtain ⟨P, rfl⟩ := hw.1.aevalEquiv.surjective r
    rw [RingHom.comp_apply, e, hw.1.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun a => by simp [hc]) fun i => by simp [hz] :
      φ.comp (MvPolynomial.eval₂Hom c z) = (MvPolynomial.aeval w : MvPolynomial κ k →ₐ[k] S).toRingHom) P
  obtain ⟨p, p0, hp⟩ := hw.isAlgebraic.isAlgebraic (φ f)
  refine w059785 α φ (by rw [e1]; exact Subtype.val_injective) d lb (fun r => ?_) hk f p p0 (by rw [e1]; exact hp)
  obtain ⟨P, rfl⟩ := hw.1.aevalEquiv.surjective r
  rw [e]
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C, h0]
  | add p q a b => rw [map_add, map_add, a, b, add_zero]
  | mul_X p j a => rw [map_mul, lb, a, MvPolynomial.eval₂Hom_X', h1, mul_zero, mul_zero, add_zero]

variable {L : Type} [Field L] (O : ValuationSubring L)

theorem v236714 (h : IsDiscreteValuationRing O) {π : L} (w553975 : O.valuation π < 1)
    (un : ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π) {x : L} (x0 : x ≠ 0) (x1 : O.valuation x < 1) :
    ∃ (e : ℕ) (ε : L), O.valuation ε = 1 ∧ x = ε * π ^ (e + 1) := by
  let p : O := ⟨π, (O.valuation_le_one_iff π).1 w553975.le⟩
  have ir : Irreducible p := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).2 (Ideal.ext fun a => by
    rw [O.valuation_lt_one_iff, Ideal.mem_span_singleton']
    constructor
    · intro l
      obtain ⟨b, hb⟩ := (O.valuation_le_iff _ _).1 (un a l)
      exact ⟨b, Subtype.ext hb⟩
    · rintro ⟨b, hb⟩
      exact ((O.valuation_le_iff _ _).2 ⟨b, congrArg Subtype.val hb⟩).trans_lt w553975)
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := (⟨x, (O.valuation_le_one_iff x).1 x1.le⟩ : O)) (fun z => x0 (congrArg Subtype.val z)) ir
  have e' : x = (u : O) * π ^ n := by simpa using congrArg Subtype.val e
  rcases n with _ | n
  · rw [e', pow_zero, mul_one, O.valuation_unit] at x1
    exact absurd x1 (lt_irrefl _)
  · exact ⟨n, _, O.valuation_unit u, e'⟩

theorem w457840 {x : L} (h : O.valuation x = 1) : x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem w154774 {k : Type} [Field k] [Algebra k L] (o : ∀ c : k, algebraMap k L c ∈ O) {c : k} (c0 : c ≠ 0) :
    O.valuation (algebraMap k L c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (o c)
  have h2 := (O.valuation_le_one_iff _).2 (o c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h3 : O.valuation (algebraMap k L c) ≠ 0 := by simpa using c0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)

theorem small {π t : L} (w553975 : O.valuation π < 1) (ht : t ∈ O) : O.valuation (π * t) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff t).2 ht)).trans_lt w553975

theorem w579291 {S : Type} [Field S] (φ : O →+* S) (h : IsLocalHom φ) (a : O) : φ a = 0 ↔ O.valuation a < 1 := by
  rw [← O.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff φ, isUnit_iff_ne_zero, not_not]

theorem w180734 {σ : Type} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ L) (i : σ)
    (h : ∀ a b, b ≠ i → A a b = if a = b then 1 else 0) : A.det = A i i := by
  have e : A = (1 : Matrix σ σ L).updateCol i fun a => A a i := by
    ext a b
    rw [Matrix.updateCol_apply]
    split_ifs with c
    · rw [c]
    · rw [h a b c, Matrix.one_apply]
  conv_lhs => rw [e, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem v200859 {k S κ : Type} [Field k] [CharZero k] [Field S] [Algebra k S] [Algebra k L] (δ : Derivation k L L)
    (Δ : Derivation k S S) (φ : O →+* S) (lo : IsLocalHom φ) (w374330 : ∀ x ∈ O, δ x ∈ O) {π : L} (w553975 : O.valuation π < 1)
    (un : ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π) (hπ : O.valuation (δ π) < 1) (z : κ → L) (w : κ → S)
    (hw : IsTranscendenceBasis k w) (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c)
    (hz : ∀ j, ∃ h, φ ⟨z j, h⟩ = w j) (hd : ∀ j, (δ (z j) = 0 ∧ Δ (w j) = 0) ∨ (δ (z j) = 1 ∧ Δ (w j) = 1)) (f : O) :
    φ ⟨δ f, w374330 f f.2⟩ = Δ (φ f) := by
  choose cm hc using hc
  choose w622489 hz using hz
  let D : O → O := fun f => ⟨δ f, w374330 f f.2⟩
  have w811387 : ∀ a b, D (a + b) = D a + D b := fun a b => Subtype.ext (map_add δ a.1 b.1)
  have w806956 : ∀ a b, D (a * b) = a * D b + b * D a := fun a b => Subtype.ext (δ.leibniz a.1 b.1)
  let d : O →+ S := AddMonoidHom.mk' (fun f => φ (D f) - Δ (φ f)) fun a b => by
    simp only [w811387, map_add]
    ring
  have w396367 : ∀ f, d f = φ (D f) - Δ (φ f) := fun _ => rfl
  have lb : ∀ a b, d (a * b) = φ a * d b + φ b * d a := fun a b => by
    simp only [w396367, w806956, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    ring
  let p : O := ⟨π, (O.valuation_le_one_iff π).1 w553975.le⟩
  have p0 : φ p = 0 := (w579291 O φ lo p).2 w553975
  have p1 : d p = 0 := by rw [w396367, p0, map_zero, (w579291 O φ lo (D p)).2 hπ, sub_zero]
  refine sub_eq_zero.1 (w996354 (RingHom.codRestrict (algebraMap k L) O cm) (fun j => ⟨z j, w622489 j⟩) φ w hw hc hz d lb
    (fun a => ?_) (fun j => ?_) (fun a h => ?_) f)
  · have e : D ⟨algebraMap k L a, cm a⟩ = 0 := Subtype.ext (δ.map_algebraMap a)
    show φ (D ⟨algebraMap k L a, cm a⟩) - Δ (φ ⟨algebraMap k L a, cm a⟩) = 0
    rw [e, hc, Δ.map_algebraMap, map_zero, sub_zero]
  · rw [w396367, hz]
    rcases hd j with ⟨a, b⟩ | ⟨a, b⟩
    · rw [show D ⟨z j, w622489 j⟩ = 0 from Subtype.ext a, b, map_zero, sub_zero]
    · rw [show D ⟨z j, w622489 j⟩ = 1 from Subtype.ext a, b, map_one, sub_self]
  · obtain ⟨b, hb⟩ := (O.valuation_le_iff _ _).1 (un a ((w579291 O φ lo a).1 h))
    rw [show a = b * p from Subtype.ext hb.symm, lb, p0, p1, mul_zero, zero_mul, add_zero]

theorem w634321 {k : Type} [Field k] [Algebra k L] (δ : Derivation k L L) (ε π : L) (e : ℕ) :
    δ (ε * π ^ (e + 1)) = ((e + 1 : ℕ) * ε * δ π + π * δ ε) * π ^ e := by
  rw [δ.leibniz, δ.leibniz_pow, Nat.add_sub_cancel]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end w803620.w695254
