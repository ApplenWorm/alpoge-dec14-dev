import Mathlib
import P.M94191

set_option autoImplicit false

namespace w581521.w704916

theorem w176712 {p e : ℕ} (hp : p.Prime) (he : 0 < e) {B k : Type} [CommRing B] [Field k] [CharP k p]
    (w : B →+* k) (hw : ∀ b, w b ^ p ^ e = w b) (a : k) (ha : a ^ p ^ e = a) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra B E), Algebra.Etale B E ∧ ∃ (α : E) (w' : E →+* k),
      w'.comp (algebraMap B E) = w ∧ w' α = a ∧ ∀ x, w' x ^ p ^ e = w' x := by
  haveI : ExpChar k p := ExpChar.prime hp
  have w423175 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
  have w295639 : (Polynomial.X ^ p ^ e - Polynomial.X : Polynomial B).Monic :=
    Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_X_le (by exact_mod_cast w423175))
  let P : StandardEtalePair B := ⟨Polynomial.X ^ p ^ e - Polynomial.X, w295639,
    Polynomial.derivative (Polynomial.X ^ p ^ e - Polynomial.X), ⟨1, 0, 1, by ring⟩⟩
  letI : Algebra B k := w.toAlgebra
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  have w428092 : P.HasMap a := by
    have h1 : Polynomial.aeval a (Polynomial.X ^ p ^ e - Polynomial.X : Polynomial B) = 0 := by
      simp [ha]
    have h2 : Polynomial.aeval a (Polynomial.derivative (Polynomial.X ^ p ^ e - Polynomial.X : Polynomial B)) = -1 := by
      simp [Polynomial.derivative_X_pow, hpk, zero_pow he.ne']
    refine ⟨h1, ?_⟩
    show IsUnit (Polynomial.aeval a (Polynomial.derivative (Polynomial.X ^ p ^ e - Polynomial.X : Polynomial B)))
    rw [h2]; exact isUnit_one.neg
  let L : P.Ring →ₐ[B] k := P.lift a w428092
  let F : P.Ring →ₐ[B] k :=
    { ((iterateFrobenius k p e).comp L.toRingHom) with
      commutes' := fun b => by
        show (iterateFrobenius k p e) (L (algebraMap B P.Ring b)) = algebraMap B k b
        rw [L.commutes, iterateFrobenius_def]
        exact hw b }
  have hL : L P.X = a := StandardEtalePair.lift_X _ _ _
  have hF : F = L := StandardEtalePair.hom_ext (by
    show (iterateFrobenius k p e) (L P.X) = L P.X
    rw [hL, iterateFrobenius_def, ha])
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, P.X, L.toRingHom, ?_, hL, ?_⟩
  · ext b
    simp [L, RingHom.algebraMap_toAlgebra]
  · intro x
    have := congrArg (fun φ : P.Ring →ₐ[B] k => φ x) hF
    simpa [F, iterateFrobenius_def] using this

theorem w835356 {p e : ℕ} (hp : p.Prime) (he : 0 < e) {A k : Type} [CommRing A] [Field k] [CharP k p]
    (z : A →+* k) (hz : ∀ a, z a ^ p ^ e = z a) : ∀ (n : ℕ) (a : Fin n → k), (∀ i, a i ^ p ^ e = a i) →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Algebra.Etale A B ∧ ∃ (b : Fin n → B) (w : B →+* k),
      w.comp (algebraMap A B) = z ∧ (∀ i, w (b i) = a i) ∧ ∀ x, w x ^ p ^ e = w x := by
  intro n
  induction n with
  | zero =>
    intro a _
    exact ⟨A, inferInstance, inferInstance, inferInstance, Fin.elim0, z, by ext; simp, fun i => i.elim0, hz⟩
  | succ n ih =>
    intro a ha
    obtain ⟨B, _, _, hB, b, w, hw1, w503105, w466624⟩ := ih (fun i => a i.castSucc) (fun i => ha _)
    obtain ⟨E, _, _, hE, α, w', h1, h2, h3⟩ := w176712 hp he w w466624 (a (Fin.last n)) (ha _)
    letI : Algebra A E := ((algebraMap B E).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    refine ⟨E, inferInstance, inferInstance, Algebra.Etale.comp A B E,
      Fin.snoc (fun i => algebraMap B E (b i)) α, w', ?_, ?_, h3⟩
    · rw [RingHom.algebraMap_toAlgebra, ← RingHom.comp_assoc, h1, hw1]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [h2]
      · simp only [Fin.snoc_castSucc]
        rw [← RingHom.comp_apply, h1, w503105]

theorem w484706 : w504234 := by
  intro A R k _ _ _ ι y p e _ hp he w387345 hy
  haveI : ExpChar k p := ExpChar.prime hp
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Algebra A R := ι.toAlgebra
  haveI : Algebra.Smooth A R := w387345
  obtain ⟨s, hs, hx⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A R
  obtain ⟨x, hxs, hyx⟩ : ∃ x ∈ s, y x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Ideal.span s ≤ RingHom.ker y := Ideal.span_le.2 (fun x hx => (RingHom.mem_ker).2 (hcon x hx))
    rw [hs, top_le_iff] at hle
    exact RingHom.ker_ne_top y hle
  haveI := hx x hxs
  have hu : IsUnit (y x) := isUnit_iff_ne_zero.2 hyx
  let yx : Localization.Away x →+* k := IsLocalization.Away.lift x hu
  have w281341 : yx.comp (algebraMap R (Localization.Away x)) = y := IsLocalization.Away.lift_comp x hu
  have hfr : (iterateFrobenius k p e).comp yx = yx :=
    IsLocalization.ringHom_ext (Submonoid.powers x) (by
      rw [RingHom.comp_assoc, w281341]; ext r; simp [iterateFrobenius_def, hy])
  have w108879 : ∀ r, yx r ^ p ^ e = yx r := fun r => by
    have := congrArg (fun φ : Localization.Away x →+* k => φ r) hfr
    simpa [iterateFrobenius_def] using this
  have hf : (algebraMap A (Localization.Away x)).IsStandardSmooth :=
    (RingHom.isStandardSmooth_algebraMap).2 inferInstance
  obtain ⟨n, g, w822889, hg⟩ := hf.exists_etale_mvPolynomial
  obtain ⟨B, _, _, hB, b, w, hw1, w503105, w466624⟩ := w835356 hp he (y.comp ι) (fun a => hy _) n
    (fun i => yx (g (MvPolynomial.X i))) (fun i => w108879 _)
  let φ : MvPolynomial (Fin n) A →+* B := MvPolynomial.eval₂Hom (algebraMap A B) b
  letI : Algebra (MvPolynomial (Fin n) A) B := φ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) A) (Localization.Away x) := g.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away x) := hg
  letI : Algebra (MvPolynomial (Fin n) A) k := (yx.comp g).toAlgebra
  have w667744 : w.comp φ = yx.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have e1 : g (MvPolynomial.C a) = algebraMap R (Localization.Away x) (ι a) := by
        rw [← RingHom.comp_apply, w822889, IsScalarTower.algebraMap_apply A R (Localization.Away x),
          RingHom.algebraMap_toAlgebra]
      have w694113 : w (algebraMap A B a) = y (ι a) := by
        have := congrArg (fun f : A →+* k => f a) hw1
        simpa using this
      have w033666 : yx (algebraMap R (Localization.Away x) (ι a)) = y (ι a) := by
        have := congrArg (fun f : R →+* k => f (ι a)) w281341
        simpa using this
      show w (φ (MvPolynomial.C a)) = yx (g (MvPolynomial.C a))
      rw [e1, w033666]
      simp only [φ, MvPolynomial.eval₂Hom_C]
      exact w694113
    · intro i
      simp [φ, w503105]
  let w362677 : B →ₐ[MvPolynomial (Fin n) A] k :=
    { w with
      commutes' := fun r => by
        show w (φ r) = yx (g r)
        rw [← RingHom.comp_apply, w667744, RingHom.comp_apply] }
  let w989778 : Localization.Away x →ₐ[MvPolynomial (Fin n) A] k :=
    { yx with
      commutes' := fun r => rfl }
  let T := TensorProduct (MvPolynomial (Fin n) A) B (Localization.Away x)
  let ψ : R →+* T := (Algebra.TensorProduct.includeRight : Localization.Away x →ₐ[MvPolynomial (Fin n) A] T).toRingHom.comp
    (algebraMap R (Localization.Away x))
  let y' : T →+* k := (Algebra.TensorProduct.lift w362677 w989778 (fun _ _ => Commute.all _ _)).toRingHom
  have hψ : ψ.comp ι = (algebraMap B T).comp (algebraMap A B) := by
    ext a
    have e1 : algebraMap R (Localization.Away x) (ι a) =
        algebraMap (MvPolynomial (Fin n) A) (Localization.Away x) (MvPolynomial.C a) := by
      show _ = g (MvPolynomial.C a)
      rw [← RingHom.comp_apply g, w822889, IsScalarTower.algebraMap_apply A R (Localization.Away x),
        RingHom.algebraMap_toAlgebra]
    have e2 : algebraMap A B a = algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.C a) := by
      show _ = φ (MvPolynomial.C a)
      simp [φ]
    show (Algebra.TensorProduct.includeRight : Localization.Away x →ₐ[MvPolynomial (Fin n) A] T)
      (algebraMap R (Localization.Away x) (ι a)) = algebraMap B T (algebraMap A B a)
    rw [e1, e2, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  refine ⟨T, inferInstance, ψ, y', ?_, ?_, ?_⟩
  · rw [hψ]
    exact RingHom.Etale.stableUnderComposition _ _ ((RingHom.etale_algebraMap).2 hB)
      ((RingHom.etale_algebraMap).2 inferInstance)
  · ext r
    show (Algebra.TensorProduct.lift w362677 w989778 (fun _ _ => Commute.all _ _))
      ((1 : B) ⊗ₜ[MvPolynomial (Fin n) A] (algebraMap R (Localization.Away x) r)) = y r
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    show yx (algebraMap R (Localization.Away x) r) = y r
    rw [← RingHom.comp_apply, w281341]
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [zero_pow (pow_ne_zero e hp.ne_zero)]
    | tmul u v =>
      show ((Algebra.TensorProduct.lift w362677 w989778 (fun _ _ => Commute.all _ _))
          (u ⊗ₜ[MvPolynomial (Fin n) A] v)) ^ p ^ e =
        (Algebra.TensorProduct.lift w362677 w989778 (fun _ _ => Commute.all _ _)) (u ⊗ₜ[MvPolynomial (Fin n) A] v)
      rw [Algebra.TensorProduct.lift_tmul, mul_pow]
      exact congrArg₂ (· * ·) (w466624 u) (w108879 v)
    | add u v hu w573381 =>
      rw [map_add, add_pow_char_pow, hu, w573381]

end w581521.w704916
