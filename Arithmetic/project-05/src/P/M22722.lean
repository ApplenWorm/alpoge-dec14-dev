module
public import P.M57073
public import P.M92764
public import P.M35996
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.M60378
public import P.M79032

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial w439130.V.w618655 w473788

variable (S : w192698) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def w853955 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem w749409 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ w853955 S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem v790186 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (w573381 : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (w573381.option_iff_transcendental x).2 hx
  have h2 := (w192698.w588566 S (L := Ω) _).2 h1
  exact ((((w192698.w588566 S (L := Ω) v).2 w573381).option_iff_transcendental x).1 h2) h

theorem w462417 {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem w360072 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (w883088.w075495 f.toIntAlgHom x p).symm

theorem w680936 {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w928166 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w282145 : w493200 G) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (w512847 : S.w470033 g Z w737203 ζ T₀) (δ : S.G.v294081 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.w470033 g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (w972207 : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 w972207) (hxo : w972207 w737203 = 1)
    (w141934 : w309589 S.E ζ w972207) (w858085 : w309589 S.E w972207 ζ) (w979298 : t ⊆ T₀)
    (w731994 : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.v294081 C)
      (w484959 : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.v753664 w484959 ∧ w484959 w737203 = 1 ∧ (∀ l, w596923 (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval w972207).toRingHom (algebraMap C Ω (w484959 l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (w484959 '' ↑(T₀ \ t))) (w484959 l)) ∧
      δ.w440010 S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := w512847.1
  have w088749 := w512847.2.1
  have w222497 := w512847.2.2.1
  have hbc := hδ.1
  have w514821 := hδ.2.1
  have w840286 : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H w152520 w954584 w387121 using w512847.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have w727681 : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => w152520 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have w185111 : ∀ l, v992012 g (lead l) := fun l => (w954584 l).w668931 _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have w396473 : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := w402041 w222497 (w727681 l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (w883088.w075495 (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => w972207 s
  have hxi : AlgebraicIndependent S.E u₀ := w731994.comp Sum.inl Sum.inl_injective
  have w464936 : AlgebraicIndependent ℚ u₀ := (w192698.w588566 S u₀).1 hxi
  have hxs : ∀ l, w854558 g u₀ (w972207 l) := fun l => by
    refine ⟨H l, w152520 l, w954584 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := w141934 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact w387121 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e w972207] at h1
    exact h1
  let w201609 : IntermediateField S.E Ω := w853955 S u₀
  haveI w633647 : IsScalarTower S.k w201609 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, w972207 l ∈ w201609 := fun l => (w749409 S u₀ _).2 (w592472 w464936 (hxs l))
  let u : T₀ → w201609 := fun s => ⟨w972207 s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have w118818 : AlgebraicIndependent ℚ y := (w192698.w588566 S y).1 hyi
  obtain ⟨w395471, w582664, w986635, w890278⟩ := w278649 S hG hT hS Z w737203 ζ T₀ w512847 δ o b T hδ i₀ i₁ w972207 hxh hxo w118818
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap w201609 Ω (u s)) tt
  have w734758 : AlgebraicIndependent ℚ v := (w192698.w588566 S v).1 w731994
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have w236722 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.w397981 g
    have h2 := hG.w016201 2 g
    have := hG.v904578 (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.w324033 (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, w854558 (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact w986635 s
    · exact w395471 s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact w462417 (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have w240261 : ∀ j, w854558 (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact w271834 hT.1.2.2.1 w118818 hσ hτ hvs (w395471 l) (v790186 S w734758 (hwa (.inl l)))
    · exact w271834 hT.1.2.2.1 w118818 hσ hτ hvs (w582664 l) (v790186 S w734758 (hwa (.inr (.inl l))))
    · exact w271834 hT.1.2.2.1 w118818 hσ hτ hvs (w890278 (lead l) (w185111 l) (w396473 l))
        (v790186 S w734758 (hwa (.inr (.inr l))))
  have w227511 : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.v269580 (G^[4] g)
    omega
  have w682047 : ∀ z, z ∈ (algebraMap w201609 Ω).range ↔ IsAlgebraic (gen fun i => algebraMap w201609 Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (w749409 S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (w749409 S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, w246921, w494155⟩ := w282145 (G (G^[4] g)) Ω w201609 T₀ t _ u tt w w227511 w734758 w682047 w240261
  obtain ⟨c, hcle, hc0⟩ := w060488 ha0
  obtain ⟨w', w150854, hspec⟩ := w494155 (G (G (G^[4] g))) c (hG.v269580 _).le (fun i => (hcle i).trans w246921) hc0
  let w731930 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let w035625 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap w201609 Ω (Sum.elim (fun i => (c i : w201609)) w' j)
  have w477194 : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) w201609, aeval w731930 q = 0 → aeval w035625 q = 0 := by
    intro q hq
    exact (w883088.w075495 (IsScalarTower.toAlgHom w201609 w201609 Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := w201609) w731930 w035625 w477194
  let A : Subalgebra w201609 Ω :=
    (aeval w731930 : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) w201609 →ₐ[w201609] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨w731930 j, X j, aeval_X w731930 j⟩
  let w680519 : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let w163392 : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have w640915 : Function.Injective w680519 := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w112077 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let w779527 : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let w484959 : Fin (S.r + 1) → w201609 := fun l => w' (.inl l)
  have w335495 : ∀ l, φ (w112077 l) = algebraMap w201609 Ω (w484959 l) := fun l => hφ _
  have w157691 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (w883088.w075495 (w163392.restrictScalars S.k) e p).symm
  have w276264 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (w883088.w075495 (w680519.restrictScalars S.k) e p).symm
  have w939983 : ∀ i, aeval w112077 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [w276264]
    exact (w883088.w075495 (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have w696887 : ∀ i, aeval w779527 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [w276264]
    exact (w883088.w075495 (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have w615223 : ∀ i, aeval w484959 (S.ρ i) = 0 := fun i => by
    apply (algebraMap w201609 Ω).injective
    rw [map_zero]
    refine (w883088.w075495 (IsScalarTower.toAlgHom S.k w201609 Ω) w484959 (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k w201609 Ω (w484959 l)) = fun l => φ (w112077 l) :=
      funext fun l => (w335495 l).symm
    rw [e, ← w157691, w939983 i, map_zero]
  have w179556 : w112077 w737203 = 1 := Subtype.ext (by show i₀ (ζ w737203) = 1; rw [hZc.2.1, map_one])
  have w770581 : w484959 w737203 = 1 := (algebraMap w201609 Ω).injective (by rw [← w335495, w179556, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.v294081 w201609, κ.v753664 w484959 :=
    v294081.w345183 S.homogeneous w615223 ⟨w737203, hZc.1, by rw [w770581]; exact one_ne_zero⟩
  have w205240 : w779527 o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨w521157, w575033⟩ : ∃ p : S.G.v294081 Ω, p.v753664 fun l => φ (w779527 l) :=
    v294081.w345183 S.homogeneous (fun i => by rw [← w157691, w696887 i, map_zero])
      ⟨o, hbc.1, by show φ (w779527 o) ≠ 0; rw [w205240, map_one]; exact one_ne_zero⟩
  obtain ⟨J, w513829, -⟩ := S.w255103 w680519 w640915 w163392
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).v753664 fun l => w680519 (w112077 l) :=
    S.G.w508735 S.homogeneous _ w088749
  have w472162 : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 fun l => w680519 (w779527 l) :=
    S.G.w508735 S.homogeneous _ w514821
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k w201609 Ω) κ).v753664 fun l => w163392 (w112077 l) := by
    have e : (fun l => w163392 (w112077 l)) = fun l => IsScalarTower.toAlgHom S.k w201609 Ω (w484959 l) := funext w335495
    rw [e]
    exact S.G.w508735 S.homogeneous _ hκ
  have h1 := J.add_mem ((w513829 _ _).2 ⟨w112077, hZ', hka⟩) ((w513829 _ _).2 ⟨w779527, w472162, w575033⟩)
  obtain ⟨z₂, hz₂, w346512⟩ := (w513829 _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap w201609 A ⟨w972207 l, hxC l⟩
  have w510505 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 fun l => w680519 (z₃ l) := hxh
  have w871155 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 fun l => w163392 (z₃ l) := by
    have e : (fun l => w163392 (z₃ l)) = w972207 := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := w351753 (w680519.restrictScalars S.k) w640915 (w163392.restrictScalars S.k) z₂ z₃ hz₂ w510505 w346512 w871155
  have w666504 : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), w484959 s = (c ⟨s, hs⟩ : w201609) := fun s hs => by
    apply (algebraMap w201609 Ω).injective
    rw [← w335495]
    have e : w112077 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have w114503 : ∀ l, aeval (fun o : Option T₀ => o.elim (w112077 l) fun s : T₀ => w112077 s) (H l) = 0 := fun l => by
    apply w640915
    rw [map_zero]
    refine (w360072 w680519.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => w680519.toRingHom (o.elim (w112077 l) fun s : T₀ => w112077 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← w360072, w387121 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (w484959 '' ↑(T₀ \ t))) (w484959 l) := by
    intro l
    refine w688759 _ (fun s : T₀ => w484959 s) (fun s => ?_) (w484959 l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [w666504 s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap w201609 Ω).injective
      rw [map_zero, w360072]
      have e : (fun o : Option T₀ => algebraMap w201609 Ω (o.elim (w484959 l) fun s : T₀ => w484959 s)) =
          fun o => φ.toRingHom (o.elim (w112077 l) fun s : T₀ => w112077 s) := by
        funext o
        cases o <;> simp [w335495]
      rw [e, ← w360072, w114503 l, map_zero]
    · intro h0
      have w573381 : aeval (fun s : T₀ => w112077 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply w640915
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (w396473 l))
        congr 1
        exact (w360072 w680519.toRingHom _ _)
      have h2 := congrArg φ w573381
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => w112077 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => w112077 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => w112077 s) (lead l)) from rfl,
          w360072]
        have e : (fun s : T₀ => φ.toRingHom (w112077 s)) = fun s : T₀ => algebraMap w201609 Ω (w484959 s) :=
          funext fun s => w335495 s
        rw [e, ← w360072, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' w231329 w605535 w422405 using fun l => w150854 (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.w324033 (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, w596923 (G^[40] g) (R l) := fun l => by
    have hb := (w605535 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.w668931 k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have w428503 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have w308160 : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => w231329 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, w680936]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact w402041 w222497 w308160
  have hR : ∀ l, (R l).eval₂ (aeval w972207).toRingHom (algebraMap w201609 Ω (w484959 l)) = 0 := fun l => by
    simp only [R]
    rw [w468602, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap w201609 Ω (w484959 l)) w972207) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap w201609 Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← w360072, w422405 l, map_zero]
  have hδδ' : δ.w440010 S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (v294081.w486827 w514821 (S.G.w508735 S.homogeneous _ w514821) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (w883088.w075495 i₁ b q).trans (by rw [hq, map_zero])
  have w537347 := v294081.w068481 w680519 w640915 w163392 w779527 w472162 w575033
  refine ⟨w201609, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, w633647, κ, w484959,
    R, hκ, w770581, hRb, w428503, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans w537347

end w387988.w430892.w651656
