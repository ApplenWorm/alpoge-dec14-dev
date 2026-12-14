import Mathlib

namespace w823596.K

open MvPolynomial

def w619142 {A Ω J : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (S : Finset (MvPolynomial (Σ j, ι j) A)) (P : ∀ j, ι j → Ω) : Prop :=
  ∀ c : J → Ω, ∀ m ∈ S, eval₂ e (fun x => c x.1 * P x.1 x.2) m = 0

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

theorem v282432.const (p : Prop) : v282432 (fun _ _ _ _ => p : v667774 A ι) := by
  by_cases h : p
  · exact ⟨Set.univ, .univ, fun _ _ _ _ _ => by simp [h]⟩
  · exact ⟨∅, .empty, fun _ _ _ _ _ => by simp [h]⟩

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

theorem v282432.v458903 (h : v282432 P) (k : v282432 Q) : v282432 fun Ω _ e x => P Ω e x ∨ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, w456038, w475049⟩ := k
  exact ⟨C ∪ D, h1.union w456038, fun Ω _ _ e x => or_congr (h2 Ω e x) (w475049 Ω e x)⟩

theorem v282432.v817128 (h : v282432 P) (k : v282432 Q) : v282432 fun Ω _ e x => P Ω e x → Q Ω e x := by
  exact (h.v560486.v458903 k).congr fun _ _ _ _ _ => imp_iff_not_or.symm

theorem v282432.iff (h : v282432 P) (k : v282432 Q) : v282432 fun Ω _ e x => P Ω e x ↔ Q Ω e x := by
  exact ((h.v817128 k).v873474 (k.v817128 h)).congr fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

theorem v282432.w318767 {α : Type} [Finite α] {P : α → v667774 A ι} (h : ∀ a, v282432 (P a)) :
    v282432 fun Ω _ e x => ∀ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋂ a, C a, .iInter h1, fun Ω _ _ e x =>
    (forall_congr' fun a => h2 a Ω e x).trans Set.mem_iInter.symm⟩

theorem v282432.w117924 {α : Type} [Finite α] {P : α → v667774 A ι} (h : ∀ a, v282432 (P a)) :
    v282432 fun Ω _ e x => ∃ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋃ a, C a, .iUnion h1, fun Ω _ _ e x =>
    (exists_congr fun a => h2 a Ω e x).trans Set.mem_iUnion.symm⟩

theorem v282432.subst (h : v282432 P) (φ : A →+* A') (t : ι → MvPolynomial κ A') :
    v282432 fun Ω _ e x => P Ω (e.comp φ) fun i => eval₂ e x (t i) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨_, w938722 h1 (eval₂Hom (MvPolynomial.C.comp φ) t), fun Ω _ _ e x =>
    (h2 Ω _ _).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))⟩
  refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => ?_) fun i => ?_))
    (RingHom.comap_ker _ _).symm <;> simp

theorem v282432.v182645 (h : v282432 P) (s : ι → κ) : v282432 fun Ω _ e x => P Ω e fun i => x (s i) := by
  exact (h.subst (RingHom.id A) fun i => X (s i)).congr fun _ _ _ _ _ => by simp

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

theorem v282432.w574912 {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Ω → Prop}
    (h : v282432 fun Ω _ e (x : Option ι → Ω) => P Ω e (fun i => x (some i)) (x none)) :
    v282432 fun Ω _ e x => ∃ y, P Ω e x y := by
  exact (v282432.ex (κ := Unit) (P := fun Ω _ e x y => P Ω e x (y ()))
    (h.v182645 fun o => o.elim (Sum.inr ()) Sum.inl)).congr fun _ _ _ _ _ =>
      ⟨fun ⟨_, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

theorem v282432.w366800 {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Ω → Prop}
    (h : v282432 fun Ω _ e (x : Option ι → Ω) => P Ω e (fun i => x (some i)) (x none)) :
    v282432 fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (v282432.w574912 (P := fun Ω _ e x y => ¬ P Ω e x y) h.v560486).v560486.congr fun _ _ _ _ _ => by simp

theorem v282432.w292051 {κ' : Type} [Finite κ] [Finite κ']
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → κ' → Ω) → Prop}
    (h : v282432 fun Ω _ e (x : ι ⊕ κ × κ' → Ω) =>
      P Ω e (fun i => x (.inl i)) fun i j => x (.inr (i, j))) :
    v282432 fun Ω _ e x => ∃ y, P Ω e x y := by
  exact (v282432.ex (κ := κ × κ') (P := fun Ω _ e x y => P Ω e x fun i j => y (i, j)) h).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun z => y z.1 z.2, hy⟩⟩

theorem v282432.w212462 {κ' : Type} [Finite κ] [Finite κ']
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → κ' → Ω) → Prop}
    (h : v282432 fun Ω _ e (x : ι ⊕ κ × κ' → Ω) =>
      P Ω e (fun i => x (.inl i)) fun i j => x (.inr (i, j))) :
    v282432 fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (v282432.w292051 (P := fun Ω _ e x y => ¬ P Ω e x y) h.v560486).v560486.congr fun _ _ _ _ _ => by simp

theorem v282432.v821038 [Finite κ] (s t : κ → ι) :
    v282432 (fun _ _ _ x => (fun i => x (s i)) = fun i => x (t i) : v667774 A ι) := by
  exact (v282432.w318767 fun i => v282432.eq (X (s i)) (X (t i))).congr fun _ _ _ _ _ => by
    simp [funext_iff]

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

section
variable {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']

theorem v282432.map (h : v282432 P) (f : Ω →+* Ω') (e : A →+* Ω) (x : ι → Ω) :
    P Ω' (f.comp e) (fun i => f (x i)) ↔ P Ω e x := by
  obtain ⟨C, -, h2⟩ := h
  refine (h2 _ _ _).trans ((iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_))).trans
    (h2 _ _ _).symm)
  have : eval₂Hom (f.comp e) (fun i => f (x i)) = f.comp (eval₂Hom e x) :=
    ringHom_ext (fun a => by simp) fun i => by simp
  exact (congrArg RingHom.ker this).trans (RingHom.ker_comp_of_injective _ f.injective)

theorem v282432.transfer {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → Prop}
    (h : v282432 fun Ω _ e (_ : Empty → Ω) => P Ω e) {e : A →+* Ω} {e' : A →+* Ω'}
    (k : ∀ a, e a = 0 ↔ e' a = 0) : P Ω e ↔ P Ω' e' := by
  obtain ⟨C, -, h2⟩ := h
  refine (h2 _ _ Empty.elim).trans ((iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext
    (Ideal.ext fun s => ?_)))).trans (h2 _ _ Empty.elim).symm)
  obtain ⟨a, rfl⟩ := C_surjective Empty s
  simpa using k a

theorem v282432.w946033 [Algebra.IsAlgebraic ℤ A] {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → Prop}
    (h : v282432 fun Ω _ e (_ : Empty → Ω) => P Ω e) {e : A →+* Ω} (he : Function.Injective e)
    [CharZero Ω] (k : P Ω e) : ∃ M : ℕ, M ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω']
      (e' : A →+* Ω'), (M : Ω') ≠ 0 → P Ω' e' := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 h1
  obtain ⟨c, hc, c1, c2⟩ := (w673099 _ S).1 ((h2 _ _ Empty.elim).1 k)
  have : IsDomain A := Function.Injective.isDomain e he
  obtain ⟨a, ha⟩ := C_surjective Empty c.f
  obtain ⟨r, w575353, b, hb⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero fun e => c2 (by simp [← ha, e]))
  refine ⟨r.natAbs, Int.natAbs_ne_zero.2 w575353, fun Ω' _ _ e' hM => (h2 _ _ Empty.elim).2
    ((w673099 _ S).2 ⟨c, hc, fun i => ?_, fun h0 => hM ?_⟩)⟩
  · obtain ⟨u, hu⟩ := C_surjective Empty (c.g i)
    have := c1 i
    rw [← hu, eval₂Hom_C, map_eq_zero_iff _ he] at this
    rw [← hu, this, map_zero, map_zero]
  · rw [← ha, eval₂Hom_C] at h0
    have := congrArg e' hb
    rw [map_mul, h0, zero_mul, eq_intCast, map_intCast] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice r with h | h <;> simp [h, this]

theorem v282432.induction (h : v282432 P) (e : A →+* Ω) {T : Set (ι → Ω) → Prop}
    (h₀ : ∀ s : MvPolynomial ι A, T {x | eval₂ e x s = 0}) (h₁ : ∀ X, T X → T Xᶜ)
    (h₂ : ∀ X Y, T X → T Y → T (X ∪ Y)) : T {x | P Ω e x} := by
  classical
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 h1
  have u : ∀ {α : Type} (s : Finset α) (X : α → Set (ι → Ω)), (∀ a, T (X a)) → T (⋃ a ∈ s, X a) :=
    fun s X hX => by
      induction s using Finset.induction_on with
      | empty => simpa using h₀ 1
      | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact h₂ _ _ (hX a) ih
  convert u S _ fun c => h₁ _ (h₂ _ _ (u Finset.univ _ fun i => h₁ _ (h₀ (c.g i))) (h₀ c.f))
  ext x
  simp [h2, w673099, and_left_comm]

end

macro "defn" : tactic => `(tactic| repeat' first
  | assumption | exact v282432.const _ | exact v282432.v821038 _ _ | exact v282432.v343910 _
  | refine v282432.v560486 ?_ | refine v282432.v873474 ?_ ?_ | refine v282432.v458903 ?_ ?_ | refine v282432.iff ?_ ?_
  | refine v282432.v817128 ?_ ?_ | refine v282432.w366800 ?_ | refine v282432.w574912 ?_ | refine v282432.w212462 ?_
  | refine v282432.w292051 ?_ | refine v282432.all ?_ | refine v282432.ex ?_
  | refine v282432.w318767 fun _ => ?_ | refine v282432.w117924 fun _ => ?_)

example : v282432 (fun Ω _ _ x => ∀ y : Fin 2 → Ω, y ≠ 0 → ∃ z : Fin 2 → Ω, ∀ i : Fin 3,
    z = y ∨ (fun j => x j) = z ∧ i = 0 : v667774 A (Fin 2)) := by
  defn

theorem w950296 {Ω : Type} [Field Ω] (e : A →+* Ω) (x : ι → Ω) (y : Ω)
    (s : MvPolynomial (Option ι) A) : eval₂Hom e (fun o => o.elim y x) s =
      ((optionEquivLeft A ι s).map (eval₂Hom e x)).eval y := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p n hp =>
    simp only [map_mul, hp, Polynomial.map_mul, Polynomial.eval_mul]
    cases n <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

open PrimeSpectrum Topology

theorem w555180 {X : Type} [TopologicalSpace X] [CompactSpace X] {C : Set X}
    (h : IsConstructible C) : @IsClopen X (constructibleTopology X) C := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU hr =>
    have hc : IsCompact U := by simpa using hr isCompact_univ isOpen_univ
    have h1 := hc.isOpen_constructibleTopology_of_isOpen hU
    have h2 := IsCompact.isOpen_constructibleTopology_of_isClosed (s := Uᶜ) (by simpa using hc)
      hU.isClosed_compl
    exact ⟨@IsClosed.mk _ (constructibleTopology X) _ h2, h1⟩
  | union s hs t ht h1 h2 => exact @IsClopen.union _ (constructibleTopology X) _ _ h1 h2
  | compl s hs h1 => exact @IsClopen.compl _ (constructibleTopology X) _ h1

theorem w297799 {R α : Type} [CommRing R] {C : Set (PrimeSpectrum R)} (h : IsConstructible C)
    {U : α → Set (PrimeSpectrum R)} (hU : ∀ a, IsConstructible (U a)) (k : C ⊆ ⋃ a, U a) :
    ∃ S : Finset α, C ⊆ ⋃ a ∈ S, U a := by
  have c : @CompactSpace (PrimeSpectrum R) (constructibleTopology _) :=
    @Function.Surjective.compactSpace (WithConstructibleTopology (PrimeSpectrum R)) _ _
      (constructibleTopology _) _ (WithTopology.continuous_ofTopology _) _
      (WithTopology.ofTopology_surjective _)
  have h1 := w555180 h
  have h2 := fun a => w555180 (hU a)
  let _ := constructibleTopology (PrimeSpectrum R)
  exact h1.isClosed.isCompact.elim_finite_subcover U (fun a => (h2 a).isOpen) k

end w823596.K
