import P.M82706
import P.M72380

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry w285463 Limits w614923
namespace w416140

theorem change (hW : w005952) {R R' B B' : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
    [Algebra R R'] [Algebra R B] [Algebra R B'] [Algebra R' B'] [Algebra B B'] [IsScalarTower R R' B']
    [IsScalarTower R B B'] [Algebra.IsPushout R R' B B'] (δ : Derivation R B B) (hD : w251316 δ) (hN : w300133 δ) :
    ∃ δ' : Derivation R' B' B', w251316 δ' ∧ w300133 δ' ∧ ∀ x, δ' (algebraMap B B' x) = algebraMap B B' (δ x) := by
  obtain ⟨n, P, hP⟩ := hD
  let P' := (P.baseChange R').ofAlgEquiv (Algebra.IsPushout.equiv R R' B B')
  have w573381 : ∀ i, P'.val i = algebraMap B B' (P.val i) := fun i => by
    change Algebra.IsPushout.equiv R R' B B' (1 ⊗ₜ P.val i) = _
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  have ha : ∀ p, MvPolynomial.aeval P'.val (MvPolynomial.map (algebraMap R R') p) =
      algebraMap B B' (MvPolynomial.aeval P.val p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap, ← MvPolynomial.aeval_algebraMap_apply, funext w573381]; rfl
  obtain ⟨δ', w472162⟩ := (hW R' B').1 n P'
  have key : ∀ x, δ' (algebraMap B B' x) = algebraMap B B' (δ x) := fun x => by
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective x
    rw [hP, ← ha, ← ha, w472162]
    congr 1
    unfold w094155
    rw [RingHom.map_det]
    congr 1
    ext1 i j
    refine Fin.cases ?_ (fun k => ?_) i <;> exact MvPolynomial.pderiv_map
  refine ⟨δ', ⟨n, P', w472162⟩, ?_, key⟩
  have : Algebra.FormallyUnramified R (B ⧸ Ideal.span (.range δ)) := hN
  let Q := B' ⧸ Ideal.span (.range δ')
  have h0 : ∀ x, algebraMap B' Q (algebraMap B B' (δ x)) = 0 := fun x =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, key x⟩)
  let D := (KaehlerDifferential.D R' Q).compAlgebraMap B'
  have e : ∀ (s : B) (m : Ω[Q⁄R']), s • m = algebraMap B B' s • m := fun _ _ => (algebraMap_smul B' _ _).symm
  have h1 := w163220 (.range δ) ((D.restrictScalars R).compAlgebraMap B) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨(congrArg (KaehlerDifferential.D R' Q) (h0 x)).trans (map_zero _), fun m => ?_⟩
    rw [e, ← algebraMap_smul Q, h0, zero_smul])
  have h2 : ∀ x, D x = 0 := fun x => by
    obtain ⟨p, rfl⟩ := P'.aeval_val_surjective x
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, D.map_algebraMap]
    | add p q hp hq => rw [map_add, D.map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, D.leibniz, hp, MvPolynomial.aeval_X, w573381, show D (algebraMap B B' _) = 0 from congr($h1 _)]; simp
  constructor
  rw [← Submodule.subsingleton_iff Q, ← subsingleton_iff_bot_eq_top, ← KaehlerDifferential.span_range_derivation,
    eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨s, rfl⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact h2 s

theorem w667821 (hW : w005952) {𝒳 𝒴 T T' : Scheme.{0}} {f : 𝒳 ⟶ T} {g : 𝒴 ⟶ T'} {p : 𝒴 ⟶ 𝒳} {q : T' ⟶ T}
    [IsAffineHom q] (H : IsPullback p g f q) {U δ} (h : w449565 f U δ) :
    ∃ δ', w449565 g (p ⁻¹ᵁ U) δ' ∧ ∀ a, δ' (p.app U a) = p.app U (δ a) := by
  obtain ⟨V, e, hU, hV, d, hd, hD, hN⟩ := h
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip ‹_›
  have e' : p ⁻¹ᵁ U ≤ g ⁻¹ᵁ q ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← H.w]
    exact fun x hx => e hx
  have hP := (isIso_pushoutSection_iff H le_rfl e (inf_eq_left.mpr e').symm).mp
    (isIso_pushoutSection_of_isAffineOpen H le_rfl e _ hV (hV.preimage q) hU)
  let := (f.appLE V U e).hom.toAlgebra
  let := (q.appLE V _ le_rfl).hom.toAlgebra
  let := (g.appLE _ _ e').hom.toAlgebra
  let := (p.appLE U _ le_rfl).hom.toAlgebra
  let := (f.appLE V U e ≫ p.appLE U _ le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(T, V) Γ(𝒳, U) Γ(𝒴, p ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(T, V) Γ(T', q ⁻¹ᵁ V) Γ(𝒴, p ⁻¹ᵁ U) := .of_algebraMap_eq' congr(CommRingCat.Hom.hom $(hP.w))
  have : Algebra.IsPushout Γ(T, V) Γ(T', q ⁻¹ᵁ V) Γ(𝒳, U) Γ(𝒴, p ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp hP.flip
  obtain ⟨d', h1, h2, h3⟩ := change hW (R' := Γ(T', q ⁻¹ᵁ V)) (B' := Γ(𝒴, p ⁻¹ᵁ U)) d hD hN
  refine ⟨d', ⟨_, e', hU.preimage p, hV.preimage q, d', fun _ => rfl, h1, h2⟩, fun a => ?_⟩
  rw [← hd, p.app_eq_appLE]
  exact h3 a

variable {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (b : A)

def w737709 : w907624 b →+* w907624 (φ b) := Ideal.quotientMap _ (MvPolynomial.map φ) (by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  simp [Ideal.mem_span_singleton_self])

theorem w952078 (j : Fin 2) : w737709 φ b (Ideal.Quotient.mk _ (.X j)) = Ideal.Quotient.mk _ (.X j) :=
  congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_X φ j)

theorem w470711 (a : A) : w737709 φ b (algebraMap A _ a) = algebraMap A' _ (φ a) :=
  congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_C φ a)

theorem w132245 {T : Type} [CommRing T] {s t : w907624 b →+* T}
    (h : ∀ a, s (algebraMap A _ a) = t (algebraMap A _ a))
    (h' : ∀ j, s (Ideal.Quotient.mk _ (.X j)) = t (Ideal.Quotient.mk _ (.X j))) : s = t :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h h')

theorem v030655 : IsPushout (CommRingCat.ofHom (algebraMap A (w907624 b))) (CommRingCat.ofHom φ)
    (CommRingCat.ofHom (w737709 φ b)) (CommRingCat.ofHom (algebraMap A' (w907624 (φ b)))) := by
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (w470711 φ b))⟩, ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩⟩
  have c : ∀ a, s.inl.hom (algebraMap A (w907624 b) a) = s.inr.hom (φ a) := fun a => congr($(s.condition).hom a)
  let l : w907624 (φ b) →+* s.pt := Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom s.inr.hom fun j => s.inl.hom (Ideal.Quotient.mk _ (.X j)))
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).mpr (by
      rw [RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
        ← c, ← map_mul, ← map_mul, sub_eq_zero]
      exact congrArg _ (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _))))
  have l1 : ∀ a, l (algebraMap A' _ a) = s.inr.hom a := fun a => MvPolynomial.eval₂Hom_C _ _ a
  have w079641 : ∀ j, l (Ideal.Quotient.mk _ (.X j)) = s.inl.hom (Ideal.Quotient.mk _ (.X j)) :=
    fun j => MvPolynomial.eval₂Hom_X' _ _ j
  refine ⟨CommRingCat.ofHom l, CommRingCat.hom_ext (w132245 b (fun a => ?_) fun j => ?_),
    CommRingCat.hom_ext (RingHom.ext l1), fun {m} h1 h2 => CommRingCat.hom_ext (w132245 (φ b) (fun a => ?_) fun j => ?_)⟩
  · exact (congrArg l (w470711 φ b a)).trans ((l1 _).trans (c a).symm)
  · exact (congrArg l (w952078 φ b j)).trans (w079641 j)
  · exact (congr($(h2).hom a)).trans (l1 a).symm
  · exact ((congrArg m.hom (w952078 φ b j)).symm.trans congr($(h1).hom (Ideal.Quotient.mk _ (.X j)))).trans (w079641 j).symm

theorem v272779 {𝒳 𝒴 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {g : 𝒴 ⟶ Spec (.of A')} {p : 𝒴 ⟶ 𝒳}
    (H : IsPullback p g f (spec φ)) (y : 𝒴) (h : v599059 f (p y) b) : v599059 g y (φ b) := by
  obtain ⟨Y, u, v, z, _, w573381, e, hz, hX⟩ := h
  have N := isPullback_SpecMap_of_isPushout _ _ _ _ (v030655 φ b)
  have B := (IsPullback.of_hasPullback u p).paste_vert H
  rw [e] at B
  obtain ⟨w, rfl, hw⟩ := Scheme.Pullback.exists_preimage_pullback z y hz
  have S := IsPullback.of_bot' B N
  refine ⟨Limits.pullback u p, pullback.snd u p, _, w, inferInstance,
    MorphismProperty.of_isPullback (P := @Etale) S w573381, (N.lift_snd _ _ _).symm, hw, fun j => ?_⟩
  have := hX j
  rw [← Scheme.Hom.comp_apply, S.w] at this
  rw [← w952078 φ b j]
  exact this

end w416140
end w439130.w893729.w052580
