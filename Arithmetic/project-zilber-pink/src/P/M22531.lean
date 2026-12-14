import Mathlib
import P.M68187


set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w598703.w034071

open Filter NumberField IsDedekindDomain w211692.Z w099071 w733392

noncomputable section

theorem w605463 : w598703.w678882 := by
  intro A B L _ _ _ _ _ _ _ hinj φ
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (RingHom.ker φ)
    (((RingHom.injective_iff_ker_eq_bot _).1 hinj).le.trans bot_le)
  have : Q.LiesOver (RingHom.ker φ) := ⟨hc.symm⟩
  let _ : Algebra (A ⧸ RingHom.ker φ) L := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective φ)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2
    (Ideal.quotientMap_injective' hc.le)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker φ) (B ⧸ Q) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((Algebra.IsIntegral.isIntegral (R := A) x).map_of_comp_eq (Ideal.Quotient.mk _) (Ideal.Quotient.mk Q)
      rfl).isAlgebraic⟩
  let ψ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker φ] L := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩

theorem w227968 {σ R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (φ : R →+* S)
    (x : σ → R) (G : MvPolynomial σ ℤ) : φ (MvPolynomial.aeval x G) = MvPolynomial.aeval (φ ∘ x) G :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := φ.comp (MvPolynomial.aeval x : _ →ₐ[ℤ] R).toRingHom)
    (g := (MvPolynomial.aeval (φ ∘ x) : _ →ₐ[ℤ] S).toRingHom) (RingHom.ext_int _ _) fun i => by simp) G

theorem spec {I E L : Type} [Field E] [Field L] [IsAlgClosed L] (α : MvPolynomial I ℤ →+* E)
    (β : MvPolynomial I ℤ →+* L) (hα : Function.Injective α) {b : MvPolynomial I ℤ} (hb : β b ≠ 0) :
    ∃ (S : Subring E) (χ : MvPolynomial I ℤ →+* S) (ψ : S →+* L), (∀ a, (χ a : E) = α a) ∧ (∀ a, ψ (χ a) = β a) ∧
      ∀ (m : Polynomial (MvPolynomial I ℤ)) (u : E), m.leadingCoeff ∣ b → m.eval₂ α u = 0 → u ∈ S := by
  have w277002 : α b ≠ 0 := fun h => hb (by rw [hα (h.trans α.map_zero.symm), map_zero])
  let A := Localization.Away b
  let _ : Algebra A E := (IsLocalization.Away.lift b w277002.isUnit).toAlgebra
  let _ : Algebra (MvPolynomial I ℤ) E := α.toAlgebra
  have hA : ∀ a, algebraMap A E (algebraMap _ A a) = α a := IsLocalization.Away.lift_eq b w277002.isUnit
  have : IsScalarTower (MvPolynomial I ℤ) A E := .of_algebraMap_eq fun a => (hA a).symm
  have hi : Function.Injective (algebraMap A E) := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj (Submonoid.powers b) a
    have h1 := congrArg (algebraMap A E) e
    rw [map_mul, ha, zero_mul, hA, eq_comm, map_eq_zero_iff _ hα] at h1
    rw [h1, map_zero] at e
    exact (IsLocalization.map_units A s).mul_left_eq_zero.1 e
  obtain ⟨ψ, hψ⟩ := w605463 A (integralClosure A E) L (fun a a' h => hi (congrArg Subtype.val h))
    (IsLocalization.Away.lift b hb.isUnit)
  refine ⟨(integralClosure A E).toSubring, (algebraMap A (integralClosure A E)).comp (algebraMap _ A), ψ, hA,
    fun a => (hψ _).trans (IsLocalization.Away.lift_eq b hb.isUnit a), fun m u ⟨c, hc⟩ h => ?_⟩
  have h1 : IsIntegral A (α m.leadingCoeff * u) := (isIntegral_leadingCoeff_smul m u h).tower_top
  have h2 := congrArg (algebraMap A E) (IsLocalization.Away.mul_invSelf (S := A) b)
  rw [map_mul, hA, map_one] at h2
  have h3 := (isIntegral_algebraMap (x := IsLocalization.Away.invSelf (S := A) b * algebraMap _ A c)).mul h1
  rwa [map_mul, hA, ← mul_assoc, mul_assoc _ (α c), ← map_mul, mul_comm c, ← hc, mul_comm _ (α b), h2,
    one_mul] at h3

theorem w111418 : w598703.w085967 := by
  intro _ I ι _ t z y m ht hm
  have hα : Function.Injective (MvPolynomial.aeval t : _ →ₐ[ℤ] ℂ).toRingHom :=
    ht.restrictScalars (R := ℤ) Int.cast_injective
  obtain ⟨S, χ, ψ, h1, h2, h3⟩ := spec _ (MvPolynomial.aeval z : _ →ₐ[ℤ] ℂ).toRingHom hα
    (b := ∏ j, (m j).leadingCoeff) (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => (hm j).1)
  have e1 := RingHom.ext (f := S.subtype.comp χ) h1
  have e2 := RingHom.ext (f := ψ.comp χ) h2
  have key : ∀ j, ∃ r : S, w634623 t r (m j) = 0 ∧ ψ r = y j := fun j => by
    have h4 := (IsAlgClosed.splits (((m j).map χ).map S.subtype)).eq_prod_roots
    have h5 : ∀ r ∈ (((m j).map χ).map S.subtype).roots, w634623 t r (m j) = 0 := fun r hr => by
      rw [w634623, ← e1, ← Polynomial.eval_map, ← Polynomial.map_map]; exact (Polynomial.mem_roots'.1 hr).2
    generalize (((m j).map χ).map S.subtype).roots = s at h4 h5
    lift s to Multiset S using fun r hr => h3 _ r (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (h5 r hr)
    have w911673 : (m j).map χ = Polynomial.C (χ (m j).leadingCoeff) *
        (s.map fun r => Polynomial.X - Polynomial.C r).prod := Polynomial.map_injective S.subtype
      Subtype.val_injective (h4.trans (by
        rw [Polynomial.map_map, Polynomial.leadingCoeff_map_of_injective (e1 ▸ hα)]
        simp [Polynomial.map_multiset_prod]))
    have h7 := (hm j).2
    rw [w634623, ← e2, ← Polynomial.eval₂_map, w911673, Polynomial.eval₂_mul, Polynomial.eval₂_C, h2,
      mul_eq_zero_iff_left (by exact (hm j).1), Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map] at h7
    obtain ⟨r, hr, w376869⟩ := Multiset.mem_map.1 h7
    exact ⟨r, h5 _ (Multiset.mem_map_of_mem _ hr), (sub_eq_zero.1 (by simpa using w376869)).symm⟩
  choose r hr hr' using key
  refine ⟨fun j => r j, hr, fun G hG => ?_⟩
  rw [show Sum.elim t (fun j => (r j : ℂ)) = S.subtype ∘ Sum.elim (χ ∘ MvPolynomial.X) r from
    funext (by rintro (i | i) <;> simp [h1]), ← w227968, map_eq_zero_iff _ Subtype.val_injective] at hG
  rw [show Sum.elim z y = ψ ∘ Sum.elim (χ ∘ MvPolynomial.X) r from
    funext (by rintro (i | i) <;> simp [h2, hr']), ← w227968, hG, map_zero]

theorem w808600 : w598703.w151798 := by
  intro _ _ ι κ _ _ x t f ht hf
  have : IsAlgClosed w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (ht.restrictScalars (R := ℤ) Int.cast_injective).to_subtype_range
  have alg : ∀ u : ℂ, ∃ m : Polynomial (MvPolynomial s ℤ), m ≠ 0 ∧
      m.eval₂ (MvPolynomial.aeval Subtype.val : _ →ₐ[ℤ] ℂ).toRingHom u = 0 := fun u => by
    obtain ⟨p, p0, hp⟩ := hb.isAlgebraic.isAlgebraic u
    obtain ⟨m, rfl⟩ := Polynomial.map_surjective hb.1.aevalEquiv.toRingEquiv.toRingHom hb.1.aevalEquiv.surjective p
    exact ⟨m, fun h => p0 (by simp [h]), by rwa [Polynomial.aeval_def, Polynomial.eval₂_map] at hp⟩
  choose m m0 hm using fun o : Option ι => alg (o.elim (MvPolynomial.aeval (Sum.elim x t) f)⁻¹ x)
  have hinf : {ζ : w340002 | ∃ r, 0 < r ∧ ζ ^ r = 1}.Infinite := by
    choose ζ hζ using fun n : ℕ => HasEnoughRootsOfUnity.exists_primitiveRoot w340002 (n + 1)
    exact Set.infinite_of_injective_forall_mem (f := ζ) (fun a b h => Nat.succ_injective ((hζ a).unique (h ▸ hζ b)))
      fun n => ⟨n + 1, n.succ_pos, (hζ n).pow_eq_one⟩
  obtain ⟨z, hz, hbz⟩ : ∃ z : s → w340002, (∀ i, ∃ r, 0 < r ∧ z i ^ r = 1) ∧
      MvPolynomial.eval₂Hom (Int.castRingHom w340002) z (∏ o, (m o).leadingCoeff) ≠ 0 := by
    by_contra h
    push Not at h
    refine (Finset.prod_ne_zero_iff (s := Finset.univ)).2 (fun o _ => Polynomial.leadingCoeff_ne_zero.2 (m0 o))
      (MvPolynomial.map_injective (Int.castRingHom w340002) Int.cast_injective
        (MvPolynomial.funext_set (fun _ => {ζ : w340002 | ∃ r, 0 < r ∧ ζ ^ r = 1}) (fun _ => hinf) fun z hz => ?_))
    rw [MvPolynomial.eval_map, map_zero, map_zero]
    exact h z fun i => hz i trivial
  obtain ⟨S, χ, ψ, h1, h2, h3⟩ := spec _ _ hb.1 hbz
  have hS := fun o => h3 _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) (hm o)
  choose r w575353 hr using hz
  let w : ι ⊕ κ → S := Sum.elim (fun i => ⟨x i, hS (some i)⟩) fun k => χ (MvPolynomial.X ⟨t k, hs ⟨k, rfl⟩⟩)
  have hw : ∀ G : MvPolynomial (ι ⊕ κ) ℤ, S.subtype (MvPolynomial.aeval w G) =
      MvPolynomial.aeval (Sum.elim x t) G := fun G => by
    rw [w227968, show S.subtype ∘ w = Sum.elim x t from funext (by rintro (i | i) <;> simp [w, h1])]
  refine ⟨ψ ∘ w, ∏ k, r ⟨t k, hs ⟨k, rfl⟩⟩, Finset.prod_pos fun _ _ => w575353 _, fun k => ?_, ?_, fun G hG => ?_⟩
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => r ⟨t k, hs ⟨k, rfl⟩⟩) (Finset.mem_univ k)
    simp [hc, pow_mul, w, h2, hr]
  · rw [← w227968]
    refine left_ne_zero_of_mul_eq_one (b := ψ ⟨_, hS none⟩) ?_
    rw [← map_mul, ← ψ.map_one]
    exact congrArg ψ (Subtype.ext ((congrArg (· * _) (hw f)).trans (mul_inv_cancel₀ hf)))
  · rw [← w227968, show MvPolynomial.aeval w G = 0 from Subtype.ext ((hw G).trans hG), map_zero]

end

end w598703.w034071
