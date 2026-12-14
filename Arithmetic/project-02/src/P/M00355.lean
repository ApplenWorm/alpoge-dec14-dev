import P.M19701
import P.M71955
import P.M24179
import P.M50589
import P.M62884

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open w747720 in
theorem w181733 : w190637 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.w221004 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, w042267 j ρ (a • w) = (j.σ : F →+* F) a • w042267 j ρ w := fun a w => by ext <;> simp [w042267]
  have hu : ∀ e, w042267 j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using w207285 (j := j) 1 e
  obtain ⟨μ', w218542, w042049, -⟩ := o.w914355 L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (w702225 Ω F ρ), w813601 d e → w813601 (d.image (w702225.v481252 j)) (e.image (w702225.v481252 j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := v797687 (j.σ : F →+* F) (fun _ h => h) _ hT (U := w502884 (w648733 (e.image (w702225.v481252 j))) V)
      (fun s hs => Submodule.subset_span (by rw [w847048]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [w207285, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨w174028 hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', w218542, w995625 hj hm h2, w042049⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.w253013 _ (w953407 h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), w042267 j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← w635767, hvu, w896970], ?_, (w161169 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, w800028]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (w688499 j.σ V) heq
      rwa [w232609, w232609, w320887, w320887, w635767, ← w284523 hj, ← w396250 hj, ← w768982, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (w341852 hj) 1 ?_ ?_
        (fun g hg => by rw [w448381, ← w847048]; exact Submodule.subset_span hg) (by rw [w448381, w847048])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (w161169 h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [w327781, w702225.v481252, Prod.map] using w756164 hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.w422886
    refine ⟨c, ?_⟩
    rw [v276773 h]
    rintro _ ⟨v, w573381, rfl⟩
    have := hc v w573381
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← w909446 j.τ _ _ hj.κ] at this

theorem v305056 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (w702225 Ω F ρ)} (h : w668408 E n d) (V : ValuationSubring F) : ∃ i ∈ d, w592866 d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem w813601.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (w702225 Ω F ρ)} (hf : w813601 d d') (h : w668408 E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ w592866 d V) (e : Fin ρ → Ω) :
    s • up F e ∈ w502884 (w648733 d') V := by
  obtain ⟨i, hi, e1⟩ := v305056 h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact w565906 h0 ((v759039 V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open v024315.v858877 in
theorem w871752 : w177684 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (w702225 Ω F ρ), f ⊆ f' → w813601 d f → w813601 e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (w673024 hf) (h.le hF.adm hV
      (w506160 hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨w046509 hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    v276773 hs hd ▸ hF.w422886⟩, z, μ, 𝒱, w604399 hs hd E h2, v422658 hs hd E n o.k.w482450 t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.w253013 _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, w506160 hs hd hV],
    by rw [one_mul, w782370 hs hd hV, heq], v276773 hs hd ▸ hp, ⟨c, p₀, w534902 hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => v276773 hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [w448381, ← w654462 hs hd hV] using Submodule.subset_span hg
  · simp only [w448381, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (w673024 hs'))
    obtain ⟨i, hi, rfl⟩ := w470998 hg
    exact hd' i hi V hV

open v024315.w816080 in
theorem w514930 : w245073 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (w702225 Ω F ρ), w813601 d e → w813601 (d.image (w702225.w942729 c)) (e.image (w702225.w942729 c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [w502884, w992298, w690845 hc', show (i.w942729 c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨w161053 hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (w382998 (d := d) b.1 hc).symm ▸ hF.w422886⟩, z, μ, 𝒱, w885711 hc h2, w479583 o.k.w482450.w633397 o.k.w482450.w041664 hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.w253013 _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, w944705], ?_,
    (w382998 (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, w501799]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (w382998 (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [v657442, w992298])⟩
  · rw [w549965, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [w992298] at hg
    exact Submodule.subset_span (by simpa using hg)

open v024315.v818345 in
theorem w409216 : w700207 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : w467740 F ρ →ₗ[F] w467740 F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (w702225 Ω F ρ), (w648733 (e.image (w702225.v157470 m)) : Set (w467740 F ρ)) = T '' w648733 e := fun e => by
    rw [w718541, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (w702225 Ω F ρ), w813601 d e → w813601 (d.image (w702225.v157470 m)) (e.image (w702225.v157470 m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (w273081 m hm).surjective v
    have := w568194 T (U := w502884 (w648733 (e.image (w702225.v157470 m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨w737027 E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    w340553 t E m hm _ d hF.w422886⟩, z, μ, 𝒱, w120268 E m hm _ d z y h2, w850326 t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.w253013 _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, w202559],
    by rw [one_mul, w882861]; exact heq, by rw [w778462 _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [w322981]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (w638071 E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [w448381]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [w448381, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [w778462 _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end w439130.w893729.v024315.w386538
