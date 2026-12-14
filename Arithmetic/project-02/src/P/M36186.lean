module
public import P.M97412

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open AlgebraicGeometry w596018

private theorem w826305 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : w596018 k}

private def w691951 (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem w691951.v665726 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    w691951 x w 0 :=
  ⟨0, by simp⟩

private theorem w691951.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : w691951 x w ω₁) (h₂ : w691951 x w ω₂) : w691951 x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem w691951.v121055 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : w691951 x w ω₁) (h₂ : w691951 x w ω₂) : w691951 x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem w691951.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : w691951 x w ω) :
    w691951 x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem w808336 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, w691951 x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), w078076 x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    w691951 x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact w691951.v665726
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem w174801 {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.w667821 b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, w691951 x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    w691951 x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.w667821 b).1 := (V.w667821 b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      w078076 x p := fun p hp => (V.w663707 b p).2 hp x hxb
  have w114966 : ∀ r : Γ(V.X, (V.w667821 b).1), w691951 x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine w808336 hg hadj ((V.w663707 b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, w826305 hz hxb r⟩
  let : Algebra Γ(V.X, (V.w667821 b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, w573381⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at w573381
  have w001722 := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) w573381
  rw [map_mul] at w001722 hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← w001722, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((w114966 r).v121055 ((w114966 s).smul a)).smul v

private theorem w434844 [NumberField k] (w586463 : w890880)
    (V : w596018 k) (D : V.X.IdealSheafData) (hD : w628910 D) (x' : V.X)
    (w005232 : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        w691951 x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, w902641, w641463⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := w586463 k V x' w005232 n _ w902641
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.w531633 x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.w483615 b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.w667821 b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, w641463, ?_⟩
  · exact (U.1.isOpen.inter (V.w667821 b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have w538510 : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine w174801 hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (w538510 i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, w826305 (hO i j) (w538510 i j), w826305 hy hxU]

theorem w090283 (w095606 : w360520)
    (w586463 : w890880) {k : Type} [Field k] [NumberField k]
    (V : w596018 k) (D : V.X.IdealSheafData) (hD : w628910 D) :
    ∃ (t : ℕ) (u : Fin t → V.K), w215446 D u := by
  choose U f J W w909655 hxW hWU w641463 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => w434844 w586463 V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.w667821 b).1 : Set V.X) := by
      ext x
      simpa using V.w531633 x
    rw [this]
    exact isCompact_iUnion fun b => (V.w667821 b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', w005232⟩ := w095606 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', w005232⟩, hxx'.mem_open (w909655 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W w909655 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, w641463 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact w826305 (X := V.X) _ _ _

end w439130.V.w052580
