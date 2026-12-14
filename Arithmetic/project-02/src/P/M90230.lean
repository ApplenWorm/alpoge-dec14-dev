import P.M00355
import P.M75838
import P.M43870

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w514595.v121055 {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (w702225 Ω F ρ)} {V : ValuationSubring F}
    (hF : w514595 t E N b d d' V) (T : w467740 F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ w592866 d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : w702225 Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem w702225.g hi))
  rw [← e, map_add]
  refine U.add_mem (w940370 T ?_ hy) (w940370 T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact w738408 hl.w596062 (h u hu.le e)

open v024315.v992012 in
theorem w756273 : w959243 := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.w265582.w946033 Ω F (w467740 F ρ) (w648733 d') i.g fun V hV =>
    (he.w253013 V fun a _ => hV a).v121055 LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (w017175 V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc w626819 hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := w046310 c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open v024315.w712604 in
theorem w088586 : w659582 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have w544947 : w476863 L t := o.k.w453110 hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have w253013 := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.w253013 V fun a _ => hV a
  have hA := w415629 w544947 d fun i hi => w415629 w544947 Finset.univ fun j _ =>
    w807812 w544947 o.w265582.w946033 _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := w415629 w544947 d fun i hi => w415629 w544947 d fun i' hi' => w415629 w544947 Finset.univ fun j _ =>
    w807812 w544947 o.w265582.w946033 (v347419 d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [w672283, w460920 V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.v674267 V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.v674267 V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := w415629 w544947 d fun i hi => w807812 w544947 o.w265582.w946033 (w310956 E d) (w687699 E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := w253013 V hV
    obtain ⟨i₀, hi₀, e⟩ := v305056 hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine w225901 ?_ (hl.log _ (Finset.mem_image_of_mem w702225.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine w565906 h0 ?_ (Submodule.subset_span (by rw [w903637]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((v759039 V h0).1 (hu.trans e).le) hl.w596062
  have hS := w415629 w544947 d' fun i hi => w415629 w544947 Finset.univ fun j _ =>
    w807812 w544947 o.w265582.w946033 (d.image w702225.s) (i.g.1 j) fun V hV =>
      (w253013 V hV).v121055 (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact w738408 (hV (e j)) ((w672283 V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (w253013 ⊤ fun _ => trivial).v121055 (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine w633383 (w544947.both _ _ (o.w262378 L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (w544947.both _ _ hA (w544947.both _ _ hM (w544947.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, w573381⟩
  have lE : ∃ c : L, ∀ v ∈ v142819 b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v w573381 => by simpa using hκ v w573381⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => w947001 hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => w903637 E d ▸ hl i hi V hV, lE⟩
  obtain ⟨w905690, hsg, hc⟩ := hs V hV
  obtain ⟨m, w424745, hvu⟩ := v305056 hF.adm V
  obtain ⟨m', w731127, w173606⟩ : ∃ i ∈ d, v458770 d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => w905690 (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [w173606, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : w467740 F ρ) ∈ v657442 V (m.s * 1) (up F '' v142819 b.1 d) :=
    w793681 (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact w094216 _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ w424745, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [w972818, ← w584171], fun g hg => ?_, by simp [w972818]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := v858877.w470998 hg
  · refine w871686 (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (w672283 V _ _).1 (hm i hi m' w731127 j (by simp) V hV)
      rw [w460920 V hd, hvu, w173606, ← map_mul] at this
      rw [div_div]
      exact (v759039 V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [w903637, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact w807080 hu ((v759039 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (v759039 V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (w672283 V _ _).1 (w573381 i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ w702225.s) = _ from hvu] at this

end w439130.w893729.v024315.w386538
