import P.M87184

set_option linter.unusedSectionVars false
namespace w242173.K

open MvPolynomial
variable {J K : Type} [Finite J] [Finite K] {ι : J → Type} {κ : K → Type}

noncomputable def w186798 {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) : MvPolynomial J R :=
  eval₂ (C.comp e) (fun x => X x.1 * C (P x.1 x.2)) m

theorem w899612 {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) (c : J → R) :
    eval c (w186798 e P m) = eval₂ e (fun x => c x.1 * P x.1 x.2) m := by
  rw [w186798, eval₂_comp_left]
  congr 1
  · ext; simp
  · funext x; simp

theorem w943220 {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (g : R →+* R')
    (e : A →+* R) (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) :
    MvPolynomial.map g (w186798 e P m) = w186798 (g.comp e) (fun j i => g (P j i)) m := by
  rw [w186798, eval₂_comp_left, w186798]
  congr 1
  · ext1; simp
  · funext x; simp

theorem w110978 {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω}
    (h : ∀ m ∈ S, w186798 e P m = 0) : w619142 e S P := fun c m hm => by
  rw [← w899612, h m hm, map_zero]

theorem w497995 {A Ω : Type} [CommRing A] [Field Ω] [Infinite Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    w619142 e S P ↔ ∀ m ∈ S, w186798 e P m = 0 :=
  ⟨fun h m hm => MvPolynomial.funext fun c => by rw [w899612, h c m hm, map_zero], w110978⟩

theorem w086947 {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {Q : (∀ j, ι j → Ω) → Prop}
    (h : ∀ P, (∀ m ∈ S, eval₂ e (fun x => P x.1 x.2) m = 0) ↔ Q P)
    (k : ∀ P (c : J → Ω), Q P → Q fun j => c j • P j) (P : ∀ j, ι j → Ω) : w619142 e S P ↔ Q P :=
  ⟨fun a => (h P).1 (by simpa using a 1), fun a c => (h _).2 (k P c a)⟩

theorem w619142.smul {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} (h : w619142 e S P) (c : J → Ω) :
    w619142 e S fun j => c j • P j := fun c' m hm => by
  simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using h (fun j => c' j * c j) m hm

theorem w619142.v040221 {A R Ω Ω' : Type} [CommRing A] [CommRing R] [Field Ω] [Infinite Ω] [Field Ω']
    {f : R →+* Ω} (hf : Function.Injective f) (g : R →+* Ω') {e : A →+* R}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → R}
    (h : w619142 (f.comp e) S fun j i => f (P j i)) : w619142 (g.comp e) S fun j i => g (P j i) :=
  w110978 fun m hm => by
    have := w497995.1 h m hm
    rw [← w943220, map_eq_zero_iff _ (map_injective f hf)] at this
    rw [← w943220, this, map_zero]

theorem w619142.map {A Ω Ω' : Type} [CommRing A] [Field Ω] [Infinite Ω] [Field Ω'] (f : Ω →+* Ω')
    {e : A →+* Ω} {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    w619142 (f.comp e) S (fun j i => f (P j i)) ↔ w619142 e S P :=
  have := Infinite.of_injective f f.injective
  ⟨fun h => h.v040221 f.injective (RingHom.id Ω),
    fun h => w619142.v040221 (f := RingHom.id Ω) Function.injective_id f h⟩

theorem w780367 {R Ω : Type} [CommRing R] [Field Ω] (φ : R →+* Ω) (q : Ideal R) [q.IsPrime]
    (h : RingHom.ker φ ≤ q) : ∃ (V : ValuationSubring Ω) (ψ : R →+* V),
      V.subtype.comp ψ = φ ∧ ∀ x, x ∈ q ↔ ¬ IsUnit (ψ x) := by
  have hu : ∀ y : q.primeCompl, IsUnit (φ y) := fun y => isUnit_iff_ne_zero.2 fun k => y.2 (h k)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime q) hu)
  refine ⟨V, ((IsLocalization.lift hu).codRestrict V.toSubring hV).comp
    (algebraMap R (Localization.AtPrime q)), RingHom.ext fun x => IsLocalization.lift_eq hu x,
    fun x => ?_⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff ((IsLocalization.lift hu).codRestrict V.toSubring hV) _).symm

theorem w978094 {R : Type} [CommRing R] {p q : PrimeSpectrum R} (h : p.asIdeal ≤ q.asIdeal) :
    ∃ (Ω Ω' : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Field Ω') (_ : IsAlgClosed Ω')
      (V : ValuationSubring Ω) (φ : R →+* V) (g : V →+* Ω'),
      RingHom.ker (V.subtype.comp φ) = p.asIdeal ∧ RingHom.ker (g.comp φ) = q.asIdeal := by
  have hφ : RingHom.ker ((algebraMap p.asIdeal.ResidueField
      (AlgebraicClosure p.asIdeal.ResidueField)).comp (algebraMap R _)) = p.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]
  obtain ⟨V, ψ, h1, h2⟩ := w780367 _ q.asIdeal (hφ.le.trans h)
  refine ⟨_, AlgebraicClosure (IsLocalRing.ResidueField V), inferInstance, inferInstance,
    inferInstance, inferInstance, V, ψ,
    (algebraMap (IsLocalRing.ResidueField V) _).comp (IsLocalRing.residue V),
    (congrArg RingHom.ker h1).trans hφ, Ideal.ext fun x => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, map_eq_zero,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]

def w843906 {F Ω : Type} [CommRing F] [Field Ω] (e : F →+* Ω)
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) (P : ∀ j, ι j → Ω) : Prop :=
  ∃ Q : ∀ k, κ k → Ω, (∀ k, Q k ≠ 0) ∧ w619142 e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) P Q)

theorem w162122 {F : Type} [CommRing F] [∀ k, Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    v282432 fun _ _ e (x : (Σ j, ι j) → _) => w843906 e S fun j i => x ⟨j, i⟩ := by
  have d1 := (v282432.w318767 fun k : K => (v282432.v343910 (A := F)
      fun i : κ k => (Sum.inr ⟨k, i⟩ : (Σ j, ι j) ⊕ Σ k, κ k)).v560486).v873474
    (v282432.w646542 S (Sum.rec (motive := fun x => Sum.elim ι κ x → MvPolynomial ((Σ j, ι j) ⊕ Σ k, κ k) F)
      (fun j i => X (.inl ⟨j, i⟩)) fun k i => X (.inr ⟨k, i⟩)))
  have d2 := v282432.ex (A := F) (ι := Σ j, ι j) (κ := Σ k, κ k) (P := fun Ω _ e x y =>
    (∀ k, (fun i => y ⟨k, i⟩) ≠ 0) ∧ w619142 e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω)
      (fun j i => x ⟨j, i⟩) fun k i => y ⟨k, i⟩)) (d1.congr fun Ω _ _ e x => by
        refine and_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
        funext z i
        rcases z with j | k <;> exact eval₂_X _ _ _)
  exact d2.congr fun Ω _ _ e x => ⟨fun ⟨y, h⟩ => ⟨_, h⟩, fun ⟨Q, h⟩ => ⟨fun x => Q x.1 x.2, h⟩⟩

theorem w980756 {F Ω Ω' : Type} [CommRing F] [Field Ω] [Infinite Ω] [Field Ω']
    [∀ k, Finite (κ k)] {S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)}
    (V : ValuationSubring Ω) (e : F →+* V) (g : V →+* Ω') (P : ∀ j, ι j → V)
    (h : w843906 (V.subtype.comp e) S fun j i => V.subtype (P j i)) :
    w843906 (g.comp e) S fun j i => g (P j i) := by
  obtain ⟨Q, w828684, hQ⟩ := h
  have : ∀ k, ∃ i, Q k i ≠ 0 ∧ ∀ i', (Q k i)⁻¹ * Q k i' ∈ V := fun k => by
    obtain ⟨i0, h0⟩ := Function.ne_iff.1 (w828684 k)
    have : Nonempty (κ k) := ⟨i0⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => V.valuation (Q k i)
    have n0 : Q k i ≠ 0 := fun z => h0 (by simpa [z] using hi i0)
    refine ⟨i, n0, fun i' => ?_⟩
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hi i') zero_le
  choose i n0 hi using this
  let W : ∀ x, Sum.elim ι κ x → V :=
    Sum.rec (motive := fun x => Sum.elim ι κ x → V) P fun k a => ⟨_, hi k a⟩
  have e1 : (fun x a => V.subtype (W x a)) =
      fun x => Sum.elim (1 : J → Ω) (fun k => (Q k (i k))⁻¹) x •
        Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) (fun j i => V.subtype (P j i)) Q x := by
    funext z a
    rcases z with j | k
    · exact (one_mul _).symm
    · rfl
  have h3 := w619142.v040221 (S := S) (f := V.subtype) (e := e) Subtype.val_injective g (P := W)
    (by rw [e1]; exact hQ.smul _)
  refine ⟨fun k a => g ⟨_, hi k a⟩, fun k z => ?_, ?_⟩
  · have : g ⟨_, hi k (i k)⟩ = 0 := congrFun z (i k)
    rw [show (⟨_, hi k (i k)⟩ : V) = 1 from Subtype.ext (inv_mul_cancel₀ (n0 k)), map_one] at this
    exact one_ne_zero this
  · refine Eq.mp (congrArg _ ?_) h3
    funext z a
    rcases z with j | k <;> rfl

theorem w619142.elim {F : Type} [Field F] [∀ j, Finite (ι j)] [∀ k, Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) F), ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (e : F →+* Ω) (P : ∀ j, ι j → Ω), w619142 e S' P ↔ ∃ Q : ∀ k, κ k → Ω, (∀ k, Q k ≠ 0) ∧
        w619142 e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) P Q) := by
  obtain ⟨D, hD, h⟩ := w162122 S
  have h' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : MvPolynomial (Σ j, ι j) F →+* Ω)
      (p : PrimeSpectrum _), RingHom.ker ψ = p.asIdeal →
      (w843906 (ψ.comp C) S (fun j i => ψ (X ⟨j, i⟩)) ↔ p ∈ D) := fun Ω _ _ ψ p hp => by
    refine (h Ω (ψ.comp C) fun x => ψ (X x)).trans (iff_of_eq (congrArg _ (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker ?_) hp
    ext <;> simp
  have cl : IsClosed D := PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible
    (fun p q hpq hp => by
      obtain ⟨Ω, Ω', _, _, _, _, V, φ, g, h1, h2⟩ := w978094 (p := p) (q := q)
        ((PrimeSpectrum.le_iff_specializes p q).2 hpq)
      exact (h' Ω' _ q h2).1 (w980756 V (φ.comp C) g (fun j i => φ (X ⟨j, i⟩))
        ((h' Ω _ p h1).2 hp))) hD
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 cl
  obtain ⟨S', rfl⟩ := IsNoetherian.noetherian I
  refine ⟨S', fun Ω _ _ e => w086947 (Q := w843906 e S) (fun P => ?_) ?_⟩
  · refine Iff.trans ?_ (h Ω e fun x => P x.1 x.2).symm
    erw [PrimeSpectrum.zeroLocus_span]
    rfl
  · rintro P c ⟨Q, w828684, hQ⟩
    refine ⟨Q, w828684, Eq.mp (congrArg _ ?_) (hQ.smul (Sum.elim c 1))⟩
    funext z
    rcases z with j | k
    · rfl
    · exact one_smul _ _

end w242173.K
