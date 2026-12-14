import P.M87714
import P.M18622

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224 w810138.w527224.w497977 Metric
open w810138.w250134 (w745613 w113124 w273828 w521144 w297603)

theorem w947351 {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem w457624 (w183395 : w810138.w666576) (hP1 : w810138.F.w047994) (hX : v568754.w444342) {D : w063846} {C : D.v410370} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : v167553 C m}
    {g : w207321} {Λ : w046264 C ζ m₀ l Y'} {R : w682678 D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (w355979 g n m)} {Γ : Subgroup (w467740 g)} (G : w892023 Λ L)
    (hU : ∀ j a, G.U j a ∈ w377109 T) (w511153 : w310941 I ζ T ξ Y J R 𝒮 Γ) (w217862 : ∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[v436134 T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, w484119 I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := w511153.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : v996760 g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ w377109 T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have w394419 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (w468274 γ.1 p.2) = f (w468274 δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((w951645 w511153 hp γ k.1).trans ((congrArg (Λ.w731930 ·⁻¹ _)
      (congrFun e k.1)).trans (w951645 w511153 hp δ k.1).symm)) k.2⟩)
  have w000881 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (w965520 (v132272 J))) =
      eval (w364621 w) (w965520 (v132272 J)) := fun w => eval_rename _ _ _
  have w351557 : ∀ w : Option (Fin n) → ℂ, w364621 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (w744098.2 fun _ => rfl).symm
  let φ' : w377109 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (w377109 T).subtype
  have w573381 : ∀ a ∈ w377109 T, val φ' a = G.j (s a) := fun a ha => w273828 φ' ha
  obtain ⟨q, hq, e⟩ := w872861 w183395 hP1 x hx G.j (rename (finSuccEquiv n).symm (w965520 (v132272 J)))
    {a | ∃ q, (w364621 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := w511153.w511153.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [w351557], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [w000881]; exact (w511153.w511153.1.mem _ hq).1)
    (fun w579066 h0 => by
      rw [w000881] at h0
      obtain ⟨r, hr, 𝓑, w277002, w747348, w583709⟩ := w511153.w511153.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (w468274 (Function.invFun cls c).1 (t (w364621 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ w277002, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (w747348 t ht).2 (w364621 w) (w409273 hr hw)
        have hm' := fun w hw => w511153.w511153.1.w050415 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (w364621 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (w364621 w)) w :=
          ((w747348 t ht).1 _ (w409273 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => w468274 (Function.invFun cls c).1 (t (w364621 w))) w :=
          (DifferentiableAt.comp (g := w177209 (Function.invFun cls c).1) (f := fun w => (t (w364621 w)).1) w
            ((v783488.w345179 g _).2 _ (w131378 w511153 (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (w532408 hX R (w131378 w511153 (hm' w hw)) Λ ((w511153.w715738 _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := w583709 _ hq (w409273 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = w468274 γ (t (w364621 a.1)) from e']
        exact w394419 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (w364621 a.1, t (w364621 a.1)) ((w747348 t ht).2 _ (w409273 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, w780697, u4⟩, hφ⟩ := w217862 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (w744098.1 (rfl : w364621 a.1 = w364621 a.1) i).trans (w744098.1 u1 i).symm
      · exact Sum.forall.2 ⟨w780697, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [w573381 b (w498144 hb), hs b hb])
    (by
      have e1 : (eval (w364621 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (w059768 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w364621, w059768, w573381 _ (w113124 T i), w521144]
      rw [w000881]
      have w632629 : J ≠ 0 := fun w632629 => w511153.nd.1 (by rw [w632629]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) w632629 ?_
      refine w297603 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg w364621 (funext fun i => w573381 _ (w113124 T i)), fun i => (congrFun e (.inl i)).symm.trans (w573381 _ (hξ i)),
    fun j a => (w573381 _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem w573453 (hC : v783488.w279442) (hX : v568754.w444342) (hE : w745613) (w183395 : w810138.w666576) (hP1 : w810138.F.w047994) : w865545 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ w511153 p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := w511153.bas
  haveI : Nontrivial (w497977.w964983 𝒮) := (w588466 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (w497977.w964983 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, w772004⟩ := a.2
    let ⟨G, hG, w659517⟩ := b.2
    (hC _ _ _ _ _ _ w511153.w511153.1 w511153.w511153.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (w772004 ⟨p, k⟩)
      (w659517 ⟨p, k⟩)).symm.trans (congrArg (w588466 ⟨p, k⟩) e)⟩).imp (fun h => w134004 fun p => (w772004 p).trans (h p p.2))
        fun h => w134004 fun p => (w659517 p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (w497977.w964983 𝒮)
  let W : Fin (n + 1) → w497977.w964983 𝒮 := fun i => w333193 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let w500984 : MvPolynomial (Fin (n + 1)) ℚ →+* w497977.w964983 𝒮 := eval₂Hom ((w220534 𝒮).comp (algebraMap ℚ ℂ)) W
  have w462557 : ∀ p : 𝒮, (w588466 p).comp w500984 = w482091 fun i => p.1.1 (finSuccEquiv n i) := fun p => v849161 fun i => by
    rw [w146092, RingHom.comp_apply, eval₂Hom_X']; rfl
  have w990987 : ∀ i, w500984.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((w220534 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact w500984.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → w500984.IsIntegralElem (w220534 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (w500984.comp MvPolynomial.C) ((w220534 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let w532075 : Fin m → w497977.w964983 𝒮 := fun i => w333193 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, w500984.IsIntegralElem (w532075 i) := fun i => by
    obtain ⟨q, hq, e⟩ := w021587.1 (hξ i)
    refine ⟨q, hq, w134004 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := w511153.w715738 p p.2
    rw [Polynomial.hom_eval₂, w462557, map_zero, ← funext (w744098.1 e1), show w588466 p (w532075 i) = val φ (ξ i) from e2 i]
    exact w766869 φ (hξ i) e
  let U : Bool → Λ.A → w497977.w964983 𝒮 := fun b a => w333193 (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (w532408 hX R (w131378 w511153 hp) Λ ((w511153.w715738 p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, w500984.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, w087246, w105579⟩ := Λ.small I.c₀
    refine w947351 w500984 (fun c => iX (I.u b c)) w087246.1 (w134004 fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (w511153.w715738 p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← w105579 _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (w588466 p) (aeval_X (fun c => w532075 (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨w552858, φ₀, e1, e2⟩ := w511153.w715738 p₀ hp₀
  have w105903 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := w599980 hT φ₀ (by rw [funext (w744098.1 e1)]; exact w105903)
  have w415066 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (w113124 T i)).trans (w744098.1 e1 i)
  have w329916 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := w770869 hE hT.1 w500984 (w588466 ⟨p₀, hp₀⟩) j (by
    rw [w462557]; exact v849161 fun i => by rw [w146092, RingHom.comp_apply, w146092, w415066])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : w892023 Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (w588466 ⟨p, hp⟩)
    exact ⟨ψ, ⟨w744098.2 fun i => hψ _ (w990987 i) _ (w415066 i), fun i => (hψ _ (iX i) _ (w329916 i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨w744098.2 w415066, fun i => (w329916 i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, w457624 w183395 hP1 hX G v1 w511153 h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext w329916]; exact w552858
  · obtain ⟨ψ, ⟨u1, w780697, w991243⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := w599980 hT ψ (by rw [funext (w744098.1 u1), e]; exact w105903)
    obtain ⟨s, hs⟩ := w240783 hT j j' fun i => by rw [hj' _ (w113124 T i), w744098.1 u1 i, e, w415066]
    have k : ∀ a ∈ w377109 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (w498144 h)).trans (ha a h)),
      w744098.2 fun i => (k _ (w113124 T i)).trans (w744098.1 u1 i), fun i => (w780697 i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (w991243 b a)⟩

end w581521.H.E
