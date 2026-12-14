import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open TensorProduct

section
variable {A C B : Type} [CommRing A] [CommRing C] [CommRing B] [IsDomain B]

theorem w440908 [Algebra C B] [Module.Finite C B] : Finite (B ≃ₐ[C] B) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := B)
  choose P m e using fun b : B => (Algebra.IsIntegral.isIntegral b : IsIntegral C b)
  refine Finite.of_injective (β := ∀ b : s, (P b).rootSet B) (fun g b => ⟨g b, (m b).mem_rootSet.2 (by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def, e, map_zero])⟩) fun g g' h => AlgEquiv.toLinearMap_injective
      (LinearMap.ext_on hs fun b k => congrArg Subtype.val (congrFun h ⟨b, k⟩))

theorem mid [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B] [Algebra.Etale A B] [Module.Finite A B]
    (inj : Function.Injective (algebraMap C B)) (inv : ∀ b, (∀ g : B ≃ₐ[C] B, g b = b) → b ∈ (algebraMap C B).range) :
    Algebra.Etale A C ∧ Module.Finite A C := by
  classical
  have : Module.Finite C B := .of_restrictScalars_finite A C B
  have := @Fintype.ofFinite _ (w440908 (C := C) (B := B))
  obtain ⟨tr, ht⟩ : ∃ tr : B →ₗ[C] C, ∀ b, algebraMap C B (tr b) = ∑ g : B ≃ₐ[C] B, g b := by
    refine ⟨LinearMap.codRestrictOfInjective (∑ g : B ≃ₐ[C] B, g.toLinearMap) (Algebra.linearMap C B) inj fun b => inv _ fun g => ?_,
      fun b => (LinearMap.codRestrictOfInjective_comp_apply _ (Algebra.linearMap C B) inj _ b).trans (LinearMap.sum_apply ..)⟩
    simp only [LinearMap.sum_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  obtain ⟨t, t1, t2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := A) (S := B)).1 inferInstance
  let μ (g h : B ≃ₐ[C] B) := Algebra.TensorProduct.productMap (g.toAlgHom.restrictScalars A) (h.toAlgHom.restrictScalars A)
  have δ : ∀ g h, μ g h t = if h = g then 1 else 0 := fun g h => by
    split_ifs with e
    · have : μ g h = (g.toAlgHom.restrictScalars A).comp (Algebra.TensorProduct.lmul' A) := by ext <;> simp [μ, e]
      rw [this, AlgHom.comp_apply, t2, map_one]
    · obtain ⟨b, n⟩ := not_forall.1 (mt AlgEquiv.ext e)
      have := congrArg (μ g h) (t1 b)
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by simpa [μ, sub_eq_zero] using n)
  obtain ⟨c, hc⟩ : (1 : C) ∈ LinearMap.range tr := by
    refine (Ideal.eq_top_iff_one _).1 ((Ideal.map_eq_top_iff _ inj Algebra.IsIntegral.isIntegral).1 ((Ideal.eq_top_iff_one _).2 ?_))
    have : ∀ t, ∑ h, μ 1 h t ∈ Ideal.map (algebraMap C B) (LinearMap.range tr) := fun t => by
      induction t with
      | tmul x y => simpa [μ, ht, Finset.mul_sum] using Ideal.mul_mem_left _ x (Ideal.mem_map_of_mem (algebraMap C B) (I := LinearMap.range tr) ⟨y, rfl⟩)
      | add x y a b => simpa [Finset.sum_add_distrib] using add_mem a b
    simpa [δ] using this t
  let r : B →ₗ[A] C := (tr ∘ₗ LinearMap.mulLeft C c).restrictScalars A
  have l1 : ∀ u x, tr (algebraMap C B u * x) = u * tr x := fun u x => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have w079641 : ∀ u x, r (algebraMap C B u * x) = u * r x := fun u x => (congrArg tr (mul_left_comm ..)).trans (l1 ..)
  have w166225 : ∀ u, r (algebraMap C B u) = u := fun u => (congrArg tr (mul_comm ..)).trans (by rw [l1, hc, mul_one])
  have : Module.Finite A C := .of_surjective r fun u => ⟨_, w166225 u⟩
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : Module.Projective A C := .of_split (IsScalarTower.toAlgHom A C B).toLinearMap r (LinearMap.ext w166225)
  have : Module.FinitePresentation A C := Module.finitePresentation_of_projective A C
  have : Algebra.FormallyUnramified A C := by
    refine Algebra.FormallyUnramified.iff_exists_tensorProduct.2 ⟨TensorProduct.map r (tr.restrictScalars A) t, fun u => ?_, inj ?_⟩
    · have : ∀ t, (1 ⊗ₜ u - u ⊗ₜ 1) * TensorProduct.map r (tr.restrictScalars A) t =
          TensorProduct.map r (tr.restrictScalars A) ((1 ⊗ₜ algebraMap C B u - algebraMap C B u ⊗ₜ 1) * t) := fun t => by
        induction t with
        | tmul x y => simp [sub_mul, l1, w079641]
        | add x y a b => simp only [map_add, mul_add, a, b]
      rw [this, t1, map_zero]
    · have : ∀ t, algebraMap C B (Algebra.TensorProduct.lmul' A (TensorProduct.map r (tr.restrictScalars A) t)) =
          ∑ g, ∑ h, g c * μ g h t := fun t => by
        induction t with
        | tmul x y => simp [r, μ, ht, Finset.sum_mul_sum, mul_assoc]
        | add x y a b => simp only [map_add, mul_add, a, b, Finset.sum_add_distrib]
      simp [this, δ, ← ht, hc]
  exact ⟨.of_formallyUnramified_of_flat, inferInstance⟩

theorem w214032 {f : A →+* C} {i : C →+* B} (w828903 : Function.Injective i)
    (inv : ∀ b, (∀ g : B ≃+* B, (∀ c, g (i c) = i c) → g b = b) → b ∈ i.range) (h1 : (i.comp f).Etale) (h2 : (i.comp f).Finite) :
    f.Etale ∧ f.Finite := by
  algebraize [f, i, i.comp f]
  exact mid w828903 fun b h => inv b fun g e => h (AlgEquiv.ofRingEquiv (f := g) e)

theorem w857142 {C' B' : Type} [CommRing C'] [CommRing B'] [Algebra C C'] [Algebra B B'] {i : C →+* B} {t : C} (n : i t ≠ 0)
    [IsLocalization.Away t C'] [IsLocalization.Away (i t) B'] {j : C' →+* B'} (a : ∀ c, j (algebraMap C C' c) = algebraMap B B' (i c))
    (inv : ∀ b, (∀ g : B ≃+* B, (∀ c, g (i c) = i c) → g b = b) → b ∈ i.range) (x : B')
    (hx : ∀ g : B' ≃+* B', (∀ c, g (j c) = j c) → g x = x) : x ∈ j.range := by
  obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj (i t) x
  obtain ⟨c, rfl⟩ := inv b fun g hg => IsLocalization.injective B' (powers_le_nonZeroDivisors_of_noZeroDivisors n) (by
    obtain ⟨g', e'⟩ : ∃ g' : B' ≃+* B', ∀ y, g' (algebraMap B _ y) = algebraMap B _ (g y) :=
      ⟨_, IsLocalization.ringEquivOfRingEquiv_eq (M := .powers (i t)) (T := .powers (i t)) (by simp [hg])⟩
    rw [← e', ← hb, map_mul, map_pow, e', hg, hx g' (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers t)
      (j := g'.toRingHom.comp j) (RingHom.ext fun y => by simp [a, e', hg])))])
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := C') t).exists_right_inv
  exact ⟨algebraMap C _ c * u ^ N, by rw [map_mul, a, ← hb, ← a, mul_assoc, ← map_pow, ← map_mul, ← mul_pow, hu, one_pow, map_one, mul_one]⟩

theorem w429917 {f : A →+* C} {i : C →+* B} {k : A →+* B} (e : i.comp f = k) (w825404 : Function.Injective f) (w828903 : Function.Injective i)
    (inv : ∀ b, (∀ g : B ≃+* B, (∀ c, g (i c) = i c) → g b = b) → b ∈ i.range) (s : A)
    (h : (Localization.awayMap k s).Etale ∧ (Localization.awayMap k s).Finite) :
    (Localization.awayMap f s).Etale ∧ (Localization.awayMap f s).Finite := by
  subst e
  obtain rfl | n := eq_or_ne s 0
  · have := IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) (S := Localization.Away (0 : A)) ⟨1, pow_one _⟩
    have := IsLocalization.subsingleton (M := Submonoid.powers (f 0)) (S := Localization.Away (f 0)) ⟨1, by simp⟩
    have b : Function.Bijective (Localization.awayMap f 0) := ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
    exact ⟨.of_bijective b, .of_surjective _ b.2⟩
  have n' : i (f s) ≠ 0 := fun z => n (w825404 (w828903 (by simpa using z)))
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors n')
  have a : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (s a : A), Localization.awayMap f s (algebraMap A _ a) =
    algebraMap B _ (f a) := fun f s a => IsLocalization.map_eq _ _
  have e : Localization.awayMap (i.comp f) s = (Localization.awayMap i (f s)).comp (Localization.awayMap f s) :=
    IsLocalization.ringHom_ext (.powers s) (RingHom.ext fun x => (a (i.comp f) s x).trans
      ((congrArg (Localization.awayMap i (f s)) (a f s x)).trans (a i (f s) (f x))).symm)
  rw [e] at h
  exact w214032 (Localization.awayMap_injective_iff.2 fun x z => ⟨0, by simpa using w828903 (z.trans (map_zero i).symm)⟩)
    (w857142 n' (a i (f s)) inv) h.1 h.2

theorem w357064 {A C S : Subring B} (l : A ≤ C) (k : C ≤ S) (le : A ≤ S)
    (inv : ∀ b ∈ S, (∀ g : B ≃+* B, (∀ y ∈ S, g y ∈ S ∧ g.symm y ∈ S) → (∀ c ∈ C, g c = c) → g b = b) → b ∈ C) (s : A)
    (h : (Localization.awayMap (Subring.inclusion le) s).Etale ∧ (Localization.awayMap (Subring.inclusion le) s).Finite) :
    (Localization.awayMap (Subring.inclusion l) s).Etale ∧ (Localization.awayMap (Subring.inclusion l) s).Finite :=
  w429917 (i := Subring.inclusion k) rfl (Subring.inclusion_injective _) (Subring.inclusion_injective _) (fun x hx =>
    ⟨⟨x.1, inv _ x.2 fun g a b => congrArg Subtype.val (hx ⟨⟨fun y => ⟨_, (a _ y.2).1⟩, fun y => ⟨_, (a _ y.2).2⟩,
      fun _ => Subtype.ext (g.symm_apply_apply _), fun _ => Subtype.ext (g.apply_symm_apply _)⟩, fun _ _ => Subtype.ext (map_mul g ..),
      fun _ _ => Subtype.ext (map_add g ..)⟩ fun y => Subtype.ext (b _ y.2))⟩, rfl⟩) s h
end

end w581521.w243304.w339835
