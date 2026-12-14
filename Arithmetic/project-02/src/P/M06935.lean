import P.M14448
import P.M75118

namespace w439130.w893729.w052580.w844756
open w614923 MvPolynomial
open scoped TensorProduct

variable {A S k : Type} [CommRing A] [IsDedekindDomain A] [CommRing S] [Algebra A S] [Field k] [Algebra A k]

theorem w405995 [Algebra.Etale A S] (ρ : S →ₐ[A] k) (a : S) (c : A) (hc : c ≠ 0) (h : a ∣ algebraMap A S c) (π : A)
    (h1 : π ∈ RingHom.ker (algebraMap A k)) (h2 : π ∉ RingHom.ker (algebraMap A k) ^ 2) :
    ∃ (m : ℕ) (s w : S), ρ s ≠ 0 ∧ ρ w ≠ 0 ∧ s * a = w * algebraMap A S π ^ m := by
  classical
  set p := RingHom.ker (algebraMap A k)
  let q : Ideal S := RingHom.ker ρ
  have : p.IsPrime := RingHom.ker_isPrime _
  have : q.IsPrime := RingHom.ker_isPrime _
  have hpq : ∀ x, algebraMap A S x ∈ q ↔ x ∈ p := fun x => by simp [p, q, RingHom.mem_ker]
  have : q.LiesOver p := ⟨Ideal.ext fun x => (hpq x).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing A S
  set L := Localization.AtPrime q
  have hm : p.map (algebraMap A L) = IsLocalRing.maximalIdeal L :=
    ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.mpr h1
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ I, s ∉ p := by
    by_contra! H
    exact h2 (pow_two p ▸ Ideal.mul_mono_right H (hI ▸ Ideal.mem_span_singleton_self π))
  have hu : IsUnit (algebraMap A L s) := by
    rw [IsScalarTower.algebraMap_apply A S L]
    exact IsLocalization.map_units L (⟨_, fun h => hs' ((hpq s).mp h)⟩ : q.primeCompl)
  have hm' : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap A L π} := by
    refine le_antisymm (hm ▸ Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hm ▸ Ideal.mem_map_of_mem _ h1))
    have := map_dvd (algebraMap A L) (Ideal.mem_span_singleton.mp (hI ▸ Ideal.mul_mem_mul hx hs))
    rw [map_mul, hu.dvd_mul_right] at this
    exact Ideal.mem_span_singleton.mpr this
  have ha : algebraMap S L a ≠ 0 := fun h0 => by
    obtain ⟨z, hz⟩ := h
    have : Module.Flat A L := .trans A S L
    have : algebraMap A L c = 0 := by rw [IsScalarTower.algebraMap_apply A S L, hz, map_mul, h0, zero_mul]
    exact hc (FaithfulSMul.algebraMap_injective A L (this.trans (map_zero _).symm))
  have hex : ∃ n, ¬ algebraMap A L π ^ n ∣ algebraMap S L a := by
    by_contra! H
    refine ha ((Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal L) Ideal.IsPrime.ne_top').le ?_)
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    rw [hm', Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (H n)
  obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (by rw [Ne, Nat.find_eq_zero]; simp)
  obtain ⟨z, hz⟩ := not_not.mp (Nat.find_min hex (m := m) (by omega))
  obtain ⟨⟨w, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
  have hw : w ∉ q := fun hw => by
    have := (IsLocalization.AtPrime.mk'_mem_maximal_iff L q w t).mpr hw
    rw [hm', Ideal.mem_span_singleton] at this
    refine Nat.find_spec hex ?_
    rw [hm1, hz, pow_succ]
    exact mul_dvd_mul_left _ this
  have : algebraMap S L (t * a) = algebraMap S L (w * algebraMap A S π ^ m) := by
    rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hz, ← IsLocalization.mk'_spec' L w t]
    ring
  obtain ⟨r, hr⟩ := (IsLocalization.eq_iff_exists q.primeCompl L).mp this
  exact ⟨m, r * t, r * w, (r * t).2, q.primeCompl.mul_mem r.2 hw, by linear_combination hr⟩

omit [IsDedekindDomain A] in
theorem w252897 {u : Fin 2 → S} {d : Fin 2 → Derivation A S S} (hc : v209447 u d) (ρ : S →ₐ[A] k) (y : Fin 2 → S)
    (hy : ∀ i, ρ (y i) = 0) (hH : ρ (v511422 d y) ≠ 0) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R)
      (_ : Algebra.Etale A R) (σ : S →ₐ[A] R) (ρ' : R →ₐ[A] k), (∀ s, ρ' (σ s) = ρ s) ∧ ∀ i, σ (y i) = 0 := by
  obtain ⟨d', hc'⟩ := hc.v108557 y
  set L := Localization.Away (v511422 d y)
  let I : Ideal L := Ideal.span (.range fun i => algebraMap S L (y i))
  have hI : ∀ i, Ideal.Quotient.mk I (algebraMap S L (y i)) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have l : ∀ x, IsLocalization.Away.liftAlgHom (S := L) (v511422 d y) hH.isUnit
    (algebraMap S _ x) = ρ x := fun x => IsLocalization.Away.lift_eq _ hH.isUnit x
  refine ⟨L ⧸ I, inferInstance, inferInstance, RingHom.etale_algebraMap.mp (w904610 _ constantCoeff
    (Ideal.Quotient.mk I) _ hc'.v508129 (fun a => ⟨C a, constantCoeff_C _ _⟩) Ideal.Quotient.mk_surjective ?_ ?_),
    IsScalarTower.toAlgHom A S _, Ideal.Quotient.liftₐ I (IsLocalization.Away.liftAlgHom (v511422 d y) hH.isUnit)
      (Ideal.span_le (I := RingHom.ker _).mpr ?_), l, hI⟩
  · refine MvPolynomial.ringHom_ext (fun a => by simp; rfl) fun i => ?_
    simpa [-Ideal.Quotient.mk_algebraMap] using (hI i).symm
  · rw [Ideal.mk_ker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have := Ideal.mem_map_of_mem (aeval (R := A) fun i => algebraMap S L (y i)).toRingHom
      (show X i ∈ RingHom.ker constantCoeff from constantCoeff_X _ _)
    simpa using this
  · rintro _ ⟨i, rfl⟩
    exact (l _).trans (hy i)

omit [IsDedekindDomain A] in
theorem w404988 {R : Type} [CommRing R] [Algebra A R] [Algebra.Etale A R] (σ : S →ₐ[A] R) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra A T) (_ : IsScalarTower A S T) (_ : Algebra.Etale S T)
      (σ' : T →ₐ[A] R) (j : R →ₐ[A] T), (∀ r, σ' (j r) = r) ∧ ∀ s, σ' (algebraMap S T s) = σ s :=
  ⟨S ⊗[A] R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.productMap σ (.id A R), Algebra.TensorProduct.includeRight, fun r => by simp, fun r => by simp⟩

theorem w121768 [IsAlgClosed k] {u : Fin 2 → S} {d : Fin 2 → Derivation A S S} (hc : v209447 u d) (ρ : S →ₐ[A] k) (g : S)
    (hg : ρ g = 0) (hd : ∀ i, ρ (d i g) = 0) (hH : ρ (v511422 d fun i => d i g) ≠ 0) (c : A) (hc0 : c ≠ 0)
    (h : algebraMap A S c ∈ Ideal.span (insert g (.range fun i => d i g))) (π : A)
    (h1 : π ∈ RingHom.ker (algebraMap A k)) (h2 : π ∉ RingHom.ker (algebraMap A k) ^ 2) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (φ : S →ₐ[A] T) (ρ' : T →ₐ[A] k) (y : Fin 2 → T) (m : ℕ),
      φ.toRingHom.Etale ∧ (aeval y : _ →ₐ[A] T).toRingHom.Etale ∧ (∀ s, ρ' (φ s) = ρ s) ∧
        (∀ i, ρ' (y i) = 0) ∧ Associated (φ g) (y 0 * y 1 - algebraMap A T (π ^ m)) := by
  obtain ⟨R, _, _, _, σ, ρ₁, hρ, hσ⟩ := w252897 hc ρ _ hd hH
  obtain ⟨m, s, w, hs, hw, e⟩ := w405995 ρ₁ (σ g) c hc0 (by
    have : Ideal.span (insert g (.range fun i => d i g)) ≤ (Ideal.span {σ g}).comap σ := by
      rw [Ideal.span_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Ideal.mem_span_singleton_self _
      · simp [hσ]
    simpa [Ideal.mem_span_singleton] using this h) π h1 h2
  obtain ⟨S', _, _, _, _, het, σ', j, hj, hi⟩ := w404988 σ
  obtain ⟨d', hc', hd'⟩ := hc.v973109 S'
  have := hc'.smooth
  have : IsNoetherianRing S' := Algebra.FiniteType.isNoetherianRing A _
  set i := algebraMap S S'
  have hdj : ∀ l r, d' l (j r) = 0 := fun l r => by
    algebraize [j.toRingHom]
    exact congr($(w842595 ((d' l).compAlgebraMap R)) r)
  obtain ⟨e', α, β, γ, he, ht⟩ := v393700 hc' (j.comp σ') (fun s => by simp [hj]) (i g)
    (fun l => by simp [hd', hi, hσ]) _ fun _ => rfl
  have hG : ∀ l, d' l (i g - j.comp σ' (i g)) = i (d l g) := fun l => by simp [hdj, hd']
  obtain ⟨T, _, _, φ, ρ', y, e1, e2, w694113, w033666, w574061, w727708, w586233⟩ := split hc' (ρ₁.comp σ') e' _ α β γ (j s) (j w)
    (fun l => i (u l) - j.comp σ' (i (u l))) ht
    (fun l => by simp [hj]) (by simp [hj]) (fun l => by rw [hG]; simp [hi, hσ])
    (by simp only [hG]; rw [w314033 i hd']; simpa [hi, hρ] using hH)
    (by have := congr(σ' $he); simp only [AlgHom.comp_apply, hj, map_one] at this; simp [this])
    (by simpa [hj] using hs) (by simpa [hj] using hw)
  refine ⟨T, inferInstance, inferInstance, φ.comp (IsScalarTower.toAlgHom A S _), ρ', y, m,
    RingHom.Etale.stableUnderComposition i φ.toRingHom (RingHom.etale_algebraMap.mpr het) e1, e2,
    fun x => (w694113 (i x)).trans (by simp [hi, hρ]), w033666, ?_⟩
  have w734877 := congr(φ (j $e))
  simp only [map_mul, map_pow, AlgHom.commutes, map_sub, AlgHom.comp_apply, hi] at w586233 w734877
  have : φ (j s) * φ (i g) = -φ (j w) * (y 0 * y 1 - algebraMap A T (π ^ m)) := by
    rw [map_pow]; linear_combination w586233 + w734877
  exact ((associated_unit_mul_left _ _ w574061).symm.trans (Associated.of_eq this)).trans
    (associated_unit_mul_left _ _ w727708.neg)

omit [IsDedekindDomain A] in
theorem v489398 {B T : Type} [CommRing B] [Algebra A B] [CommRing T] [Algebra A T] (g : S)
    (ψ : B →ₐ[A] S ⧸ Ideal.span {g}) (hψ : ψ.toRingHom.Etale) (χ : (S ⧸ Ideal.span {g}) →ₐ[A] k) (φ : S →ₐ[A] T)
    (ρ : T →ₐ[A] k) (y : Fin 2 → T) (b : A) (h1 : φ.toRingHom.Etale) (h2 : (aeval y : _ →ₐ[A] T).toRingHom.Etale)
    (h3 : ∀ s, ρ (φ s) = χ (Ideal.Quotient.mk _ s)) (h4 : ∀ i, ρ (y i) = 0)
    (h5 : Associated (φ g) (y 0 * y 1 - algebraMap A T b)) : w266345 (RingHom.ker (χ.comp ψ)) b := by
  have e1 : (Ideal.span {g}).map φ = Ideal.span {φ g} := by rw [Ideal.map_span, Set.image_singleton]
  have e2 : (Ideal.span {X 0 * X 1 - C b}).map (aeval (R := A) y) = Ideal.span {φ g} := by
    rw [Ideal.map_span, Set.image_singleton, le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h5.symm.dvd)
      (Ideal.span_singleton_le_span_singleton.mpr h5.dvd)]
    simp
  let u := Ideal.quotientMapₐ (Ideal.span {φ g}) φ (Ideal.map_le_iff_le_comap.mp e1.le)
  let v := Ideal.quotientMapₐ (Ideal.span {φ g}) (aeval (R := A) y) (Ideal.map_le_iff_le_comap.mp e2.le)
  let ρ' := Ideal.Quotient.liftₐ (Ideal.span {φ g}) ρ (Ideal.span_le (I := RingHom.ker ρ).mpr (by
    rintro _ rfl
    refine (h3 g).trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g), map_zero]))
  refine ⟨T ⧸ Ideal.span {φ g}, inferInstance, u.toRingHom.comp ψ.toRingHom, v.toRingHom, RingHom.ker ρ',
    RingHom.Etale.stableUnderComposition _ _ hψ (w904610 _ (Ideal.Quotient.mk _) (Ideal.Quotient.mk _) _ h1
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective rfl ?_),
    w904610 _ (Ideal.Quotient.mk _) (Ideal.Quotient.mk _) _ h2
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective rfl ?_,
    RingHom.ext fun a => ((u.comp ψ).commutes a).trans (v.commutes a).symm, RingHom.ker_isPrime _,
    Ideal.ext fun x => ?_, fun j => ?_⟩
  · rw [Ideal.mk_ker, Ideal.mk_ker]; exact e1.ge
  · rw [Ideal.mk_ker, Ideal.mk_ker]; exact e2.ge
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ψ x)
    change ρ' (u (ψ x)) = 0 ↔ χ (ψ x) = 0
    rw [← hs, ← h3]; rfl
  · change ρ (aeval y (X j)) = 0
    rw [aeval_X, h4]

end w439130.w893729.w052580.w844756
