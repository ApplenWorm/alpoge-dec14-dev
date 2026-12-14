import P.M87862
import P.M87413
import P.M02628
import P.M14877
import P.M56567
import P.M52206
import P.M82017
import P.M17448
import P.M27094

noncomputable section
namespace w439130.w611278.v651840
open CategoryTheory Limits AlgebraicGeometry NumberField w681870 Dual w561494 w217432 v790910 w123946 MvPolynomial w595962

theorem w605757 {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (w321856 a).Δ)
    (M : w405970 (Ideal.span {(w321856 a).polynomial})) : w024565 M.space.hom := by
  have := M.proper
  refine w455274 _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (w964962 O _ _ 3 M (w812402.w101491 _)).1 _ Q
  have w118672 : ∀ e y, w115927 M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := w118672 e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := w038372 r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := v768555 g (M.w667821 k) w
    have h' : w115927 M Q ((c.toRingHom.comp α).comp ((M.w754557 k).comp C)) fun i => c (α (M.w754557 k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, w595776], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [w118672 _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.w754557 k (X i)), k, t, (congrArg α (M.w659158 k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.w667821 k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, w595776], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem v227210 {K : Type} [Field K] {A B : w864268 K} {w608092 : w611878 A (𝓞 K)} {w810286 : w611878 B (𝓞 K)}
    (w191004 : w024565 w608092.hom) (pB : w024565 w810286.hom) : ∃ 𝒩 : w611878 (w492558.v227210 A B) (𝓞 K), w024565 𝒩.hom := by
  have := w608092.smooth
  have := w810286.smooth
  have := w608092.separated
  have := w810286.separated
  have := w608092.w004176
  have := w810286.w004176
  have w362677 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = w608092.w630204 ≫ w608092.hom :=
    w608092.isPullback.w.symm
  have w812121 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = w810286.w630204 ≫ w810286.hom :=
    w810286.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ w810286.w630204) (pullback.fst A.toOver.hom B.toOver.hom)
      w810286.hom (w608092.w630204 ≫ w608092.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz w810286.isPullback
    rwa [w362677] at this
  have top : IsPullback (pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst w608092.hom w810286.hom) w608092.w630204 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121 ≫ pullback.snd w608092.hom w810286.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ w810286.w630204 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback w608092.hom w810286.hom).flip
  exact ⟨{ left := pullback w608092.hom w810286.hom
           hom := pullback.fst w608092.hom w810286.hom ≫ w608092.hom
           smooth := inferInstance
           separated := inferInstance
           w004176 := inferInstance
           w630204 := pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121
           isPullback := top.paste_vert w608092.isPullback }, w191004.v227210 pB⟩

open w503450 in
theorem w348193 : w532392 := by
  intro g
  have hΔ : IsUnit w819115.Δ := by rw [w411889]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := w361302 w684520 w272781
  obtain ⟨M, j, w942729, -, pb, -⟩ := w952861 w684520 w819115 E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : w864268 w684520) (𝒩 : w611878 A (𝓞 w684520)),
      A.dim = g ∧ w024565 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, w354542 _ _, w492558.w339363, w968408⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨w640302, h'⟩ := v227210 (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (w810286 := ⟨M.space.left, M.space.hom, w942729,
        inferInstance, inferInstance, j, pb⟩) h (w605757 (a := w871079) hΔ M)
      exact ⟨_, w640302, (w492558.w063600 _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨w684520, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := w155026.w577104 a A
  exact ⟨_, ψ, w155026.w985196 a 𝒩, hψ, h.w134558 (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (w155026.w985196 a 𝒩).isPullback.w⟩

end w439130.w611278.v651840
