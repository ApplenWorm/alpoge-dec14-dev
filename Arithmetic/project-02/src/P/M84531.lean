module
public import P.M48503
public import P.M60378
public import P.M38419

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial w473788

variable (S : w192698) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem w208111 {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.w402805 o fun l => i (x l)) : ∃ p : S.G.v294081 M, p.v753664 fun l => φ (x l) := by
  refine v294081.w345183 S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [w883088.w075495] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := w883088.w075495 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem w444221 {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (w972207 k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval w972207 : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨w972207 l, MvPolynomial.X l, aeval_X w972207 l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w972207).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range w972207 ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨w972207 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval w972207 : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have w845738 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval w972207 : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have w559358 : ∀ l, ι (MvPolynomial.X l) = ⟨w972207 l, MvPolynomial.X l, aeval_X w972207 l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have w625085 : (algebraMap A Ω).comp ι = (aeval w972207 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval w972207 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval w972207 (MvPolynomial.X l)
      rw [w559358, aeval_X]
  have w976501 : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [w559358, hφ₀, aeval_X]
  have w177070 : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun w976501 (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with w388461
  have w285404 : φ₀ f ≠ 0 := by
    rw [w388461, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => w177070 l
  have hf : f ≠ 0 := fun h => w285404 (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have w713276 : ι (R l).leadingCoeff ≠ 0 := fun h => w177070 l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, w625085]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι w713276] at h1
    rw [w388461, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range w972207 ∪ Set.range k)
  have w074880 : A ≤ T := by
    show (aeval w972207 : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion w074880).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨w972207 l, MvPolynomial.X l, aeval_X w972207 l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := w100154.v973109 (F := Ω) w845738 χ f hf hχ φ₀.toRingHom w285404
  have w920820 : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := w920820 (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (w920820 ⟨w972207 l, MvPolynomial.X l, aeval_X w972207 l⟩).trans (hφ₀ l)⟩

theorem w359871 (δ : S.G.v294081 L) (w555256 : S.G.v294081 Ω) (w737203 : Fin (S.r + 1))
    (w972207 : Fin (S.r + 1) → Ω) (hx : w555256.v753664 w972207) (hxo : w972207 w737203 = 1) (hΛ : S.ω.Λ w737203 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.v294081 M),
      w555256.w440010 S.E X)
    (κ : S.G.v294081 C) (w484959 : Fin (S.r + 1) → C) (hκ : κ.v753664 w484959) (w770581 : w484959 w737203 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval w972207).toRingHom (algebraMap C Ω (w484959 l)) = 0)
    (hδ : δ.w440010 S.E (w555256 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.v294081 M) (x : Fin (S.r + 1) → M) (hX : X.v753664 x) (w151711 : x w737203 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.v294081 M) (y : Fin (S.r + 1) → M), κ.w440010 S.E η ∧ δ.w440010 S.E (X - η) ∧ η.v753664 y ∧
      y w737203 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := w883088.w116598 (E := S.E) w972207 x
    ((v294081.w486827 hx hX hxo w151711).1 (hgen M X))
  obtain ⟨χ, w969964⟩ := w444221 w972207 (fun l => algebraMap C Ω (w484959 l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range w972207 ∪ Set.range fun l => algebraMap C Ω (w484959 l))
  let w124289 : Fin (S.r + 1) → T := fun l => ⟨w972207 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let w122443 : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (w484959 l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have w643704 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).v753664 fun l => T.val (w122443 l) :=
    S.G.w508735 S.homogeneous _ hκ
  have w345476 : S.ω.w402805 w737203 fun l => T.val (w122443 l) :=
    ⟨hΛ, by simp [w122443, w770581], fun i => w643704.v754373 S.homogeneous i⟩
  obtain ⟨η, hη⟩ := w208111 S T.val Subtype.val_injective χ w345476
  have hyo : χ (w122443 w737203) = 1 := by
    have : w122443 w737203 = 1 := Subtype.ext (by simp [w122443, w770581])
    rw [this, map_one]
  have hκη : κ.w440010 S.E η := by
    refine (v294081.w486827 hκ hη w770581 hyo).2 fun q hq => ?_
    have h1 := w883088.w075495 (IsScalarTower.toAlgHom S.E C Ω) w484959 q
    rw [hq, map_zero] at h1
    have h2 := w883088.w075495 T.val w122443 q
    have h3 : aeval w122443 q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [w883088.w075495, h3, map_zero]
  obtain ⟨J, w513829, -⟩ := S.w255103 T.val Subtype.val_injective χ
  have h1 : (w555256, X) ∈ J := (w513829 _ _).2 ⟨w124289, hx, by convert hX using 1; exact funext w969964⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (w513829 _ _).2 ⟨w122443, w643704, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, w922698, hz2⟩ := (w513829 _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (v294081.w068481 T.val Subtype.val_injective χ z w922698 hz2), hη, hyo⟩

end w387988.w430892.w651656
