import P.M25578

namespace w242173.K

open MvPolynomial

abbrev v667774 (A ι : Type) [CommRing A] : Type 1 :=
  ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Prop

def v282432 {A ι : Type} [CommRing A] (P : v667774 A ι) : Prop :=
  ∃ C : Set (PrimeSpectrum (MvPolynomial ι A)), Topology.IsConstructible C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω),
      P Ω e x ↔ (⟨RingHom.ker (eval₂Hom e x), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C

variable {A A' ι κ : Type} [CommRing A] [CommRing A'] {P Q : v667774 A ι}
section
open PrimeSpectrum TensorProduct

theorem w938722 {C : Set (PrimeSpectrum A)} (h : Topology.IsConstructible C) (φ : A →+* A') :
    Topology.IsConstructible (comap φ ⁻¹' C) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  exact S.toSet_map φ ▸ (S.map φ).isConstructible_toSet

theorem w673099 {Ω : Type} [Field Ω] (φ : A →+* Ω) (S : ConstructibleSetData A) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ S.toSet ↔
      ∃ c ∈ S, (∀ i, φ (c.g i) = 0) ∧ φ c.f ≠ 0 := by
  simp [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.range_subset_iff,
    and_left_comm]

theorem w415048 (K Ω L : Type) [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] :
    Nontrivial (Ω ⊗[K] L) := inferInstance

theorem w342817 {Ω L : Type} [Field Ω] [Field L] (φ : A →+* Ω) (ψ : A →+* L)
    (h : RingHom.ker φ = RingHom.ker ψ) : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (i : Ω →+* T) (j : L →+* T), i.comp φ = j.comp ψ := by
  have := RingHom.ker_isPrime φ
  let K := FractionRing (A ⧸ RingHom.ker φ)
  have h2 : Function.Injective (Ideal.Quotient.lift (RingHom.ker φ) ψ fun _ ha => h.le ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let _ : Algebra K Ω := (IsFractionRing.lift φ.kerLift_injective).toAlgebra
  let _ : Algebra K L := (IsFractionRing.lift h2).toAlgebra
  refine ⟨Ω ⊗[K] L, inferInstance, w415048 K Ω L, Algebra.TensorProduct.includeLeftRingHom,
    Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => ?_⟩
  have e1 : φ a = algebraMap K Ω (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap φ.kerLift_injective (Ideal.Quotient.mk _ a)).symm
  have e2 : ψ a = algebraMap K L (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap h2 (Ideal.Quotient.mk _ a)).symm
  rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
  exact (Algebra.TensorProduct.includeRight.commutes _).symm

theorem w239091 [Finite κ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    {C : Set (PrimeSpectrum (MvPolynomial κ A))} (h : Topology.IsConstructible C) {q} (hq : q ∈ C)
    (e : comap MvPolynomial.C q = ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩) : ∃ y : κ → Ω,
      (⟨RingHom.ker (eval₂Hom φ y), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  let L := FractionRing (MvPolynomial κ A ⧸ q.asIdeal)
  let l : MvPolynomial κ A →+* L := (algebraMap _ L).comp (Ideal.Quotient.mk q.asIdeal)
  have hl : RingHom.ker l = q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L), Ideal.mk_ker]
  obtain ⟨c, hc, h1, h2⟩ := (w673099 l S).1 (by
    rwa [show (⟨RingHom.ker l, RingHom.ker_isPrime _⟩ : PrimeSpectrum _) = q from
      PrimeSpectrum.ext hl])
  obtain ⟨T, _, _, i, j, hij⟩ := w342817 φ (l.comp MvPolynomial.C) (by
    rw [← RingHom.comap_ker, hl]
    exact (congrArg PrimeSpectrum.asIdeal e).symm)
  by_contra! hn
  have h3 : map φ c.f ∈ (Ideal.span (Set.range fun k => map φ (c.g k))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    by_contra h4
    refine hn y ((w673099 _ S).2 ⟨c, hc, fun k => ?_, ?_⟩)
    · simpa [aeval_def, eval₂_map] using hy _ (Ideal.subset_span ⟨k, rfl⟩)
    · simpa [aeval_def, eval₂_map] using h4
  have k : ∀ s, eval₂Hom i (fun k => j (l (X k))) (map φ s) = j (l s) := fun s =>
    RingHom.congr_fun (f := (eval₂Hom i fun k => j (l (X k))).comp (map φ)) (g := j.comp l)
      (ringHom_ext (fun a => by simpa using RingHom.congr_fun hij a) fun k => by simp) s
  obtain ⟨n, hn⟩ := h3
  have h5 := (Ideal.span_le (I := RingHom.ker (eval₂Hom i fun k => j (l (X k))))).2 (by
    rintro _ ⟨a, rfl⟩
    exact (k _).trans (by rw [h1, map_zero])) hn
  rw [RingHom.mem_ker, map_pow, k, ← map_pow, map_eq_zero_iff _ j.injective] at h5
  exact pow_ne_zero n h2 h5

end

theorem v282432.congr (h : v282432 P) (k : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) x,
    P Ω e x ↔ Q Ω e x) : v282432 Q := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, fun Ω _ _ e x => (k Ω e x).symm.trans (h2 Ω e x)⟩

theorem v282432.eq (s t : MvPolynomial ι A) : v282432 fun _ _ e x => eval₂ e x s = eval₂ e x t := by
  exact ⟨_, (PrimeSpectrum.isConstructible_basicOpen (f := s - t)).compl, fun _ _ _ _ _ => by
    simp [sub_eq_zero]⟩

theorem v282432.v560486 (h : v282432 P) : v282432 fun Ω _ e x => ¬ P Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨Cᶜ, h1.compl, fun Ω _ _ e x => not_congr (h2 Ω e x)⟩

theorem v282432.v873474 (h : v282432 P) (k : v282432 Q) : v282432 fun Ω _ e x => P Ω e x ∧ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, w456038, w475049⟩ := k
  exact ⟨C ∩ D, h1.inter w456038, fun Ω _ _ e x => and_congr (h2 Ω e x) (w475049 Ω e x)⟩

theorem v282432.w318767 {α : Type} [Finite α] {P : α → v667774 A ι} (h : ∀ a, v282432 (P a)) :
    v282432 fun Ω _ e x => ∀ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋂ a, C a, .iInter h1, fun Ω _ _ e x =>
    (forall_congr' fun a => h2 a Ω e x).trans Set.mem_iInter.symm⟩

theorem v282432.subst (h : v282432 P) (φ : A →+* A') (t : ι → MvPolynomial κ A') :
    v282432 fun Ω _ e x => P Ω (e.comp φ) fun i => eval₂ e x (t i) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨_, w938722 h1 (eval₂Hom (MvPolynomial.C.comp φ) t), fun Ω _ _ e x =>
    (h2 Ω _ _).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))⟩
  refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => ?_) fun i => ?_))
    (RingHom.comap_ker _ _).symm <;> simp

theorem v282432.ex [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : v282432 fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    v282432 fun Ω _ e x => ∃ y, P Ω e x y := by
  obtain ⟨C, h1, h2⟩ := h
  let ψ : MvPolynomial (ι ⊕ κ) A →+* MvPolynomial κ (MvPolynomial ι A) :=
    eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (Sum.elim (fun i => MvPolynomial.C (X i)) X)
  have h3 := w938722 h1 ψ
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω) (y : κ → Ω),
      P Ω e x y ↔ (⟨RingHom.ker (eval₂Hom (eval₂Hom e x) y), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum _) ∈ PrimeSpectrum.comap ψ ⁻¹' C := fun Ω _ _ e x y => by
    refine (h2 Ω e (Sum.elim x y)).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => by simp [ψ]) ?_))
      (RingHom.comap_ker _ _).symm
    rintro (i | i) <;> simp [ψ]
  refine ⟨_, PrimeSpectrum.isConstructible_comap_image (f := MvPolynomial.C)
    (RingHom.finitePresentation_algebraMap.2 inferInstance) h3, fun Ω _ _ e x =>
    ⟨fun ⟨y, hy⟩ => ⟨_, (key Ω e x y).1 hy, PrimeSpectrum.ext ?_⟩, fun ⟨q, hq, e⟩ =>
      (w239091 _ h3 hq e).imp fun y => (key Ω _ x y).2⟩⟩
  exact (RingHom.comap_ker _ _).trans (congrArg RingHom.ker (eval₂Hom_comp_C _ _))

theorem v282432.all [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : v282432 fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    v282432 fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (v282432.ex (P := fun Ω _ e x y => ¬ P Ω e x y) h.v560486).v560486.congr fun _ _ _ _ _ => by simp

theorem v282432.v343910 [Finite κ] (s : κ → ι) :
    v282432 (fun _ _ _ x => (fun i => x (s i)) = 0 : v667774 A ι) := by
  exact (v282432.w318767 fun i => v282432.eq (X (s i)) 0).congr fun _ _ _ _ _ => by simp [funext_iff]

theorem v282432.w646542 {J : Type} [Finite J] {d : J → Type} (S : Finset (MvPolynomial (Σ j, d j) A))
    (t : ∀ j, d j → MvPolynomial ι A) :
    v282432 fun _ _ e x => w619142 e S fun j i => eval₂ e x (t j i) := by
  refine v282432.all (κ := J) (P := fun _ _ e x c => ∀ m ∈ S,
    eval₂ e (fun z => c z.1 * eval₂ e x (t z.1 z.2)) m = 0) ?_
  have k := fun m : S => (v282432.eq m.1 0).subst (κ := ι ⊕ J) (RingHom.id A)
    fun z => X (.inr z.1) * rename .inl (t z.1 z.2)
  refine (v282432.w318767 k).congr fun _ _ _ _ _ => ?_
  simp [eval₂_rename, Function.comp_def]

end w242173.K
