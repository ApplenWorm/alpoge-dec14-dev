import P.M75322

set_option autoImplicit false
noncomputable section
namespace w228282.w018871.w977970
open Matrix Complex w810138 Filter Topology MvPolynomial w228282.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} {𝔥 : Lie (g + r)} {T : w300491 (g + r)}

theorem v207062 (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : w486896) (l : w326116) (k : w582045) (w747348 : w971503) (b : w521616 g r M 𝒯) (a : w496948 𝔥 T)
include l a in
theorem w641148 : ∃ 𝔮, w668408 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.w556812 g r).2.1
  ⟨_, (h T a.1).1.w682124 l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem w041345 : ∀ q ∈ w982834 g r, q ∈ closure (w059429 (w457624 g r M) (v460018 𝔥 T)) → q ∈ w059429 (w457624 g r M) (v460018 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, w087246, w105579, w358612⟩ := w641148 l a
  obtain ⟨m1, w066881, -, w258653⟩ := l.w055765 g r g r
  obtain ⟨𝔨, w720494⟩ := w258653 𝔮 𝔥 𝔮 w087246.2.1 w105579 w358612 le_rfl
  have w221899 : ∀ {s y : w300491 (g + r)}, s ∈ w982834 g r → y ∈ w982834 g r → w228578 s y ∈ w982834 (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (w720494 _).2 ⟨T, T, rfl, w087246, w087246, w529582 _ a.1⟩
  let Γ : Subgroup (w467740 ((g + g) + (r + r))) :=
    { carrier := {δ | w419489 δ ∧ ∃ γ ∈ w457624 g r M, ∀ s ∈ w982834 g r, ∀ y ∈ w982834 g r, v089970 δ.1 (w228578 s y) = w228578 s (v089970 γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨w698765 l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [w963817 G l u' u (w221899 hs hy), w' s hs y hy, w s hs _ (w893910 G l (w822929 l v') hy),
          w963817 G l (w822929 l v') (w822929 l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [v834731, v834731]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨w208700 l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := w822929 l (inv_mem v)
        have := w303234 G l u (w221899 hs (w893910 G l i hy))
        rwa [w s hs _ (w893910 G l i hy), ← w963817 G l i (w822929 l v) hy, mul_inv_cancel, v834731] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.w269173 _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (w221899 a.1 hq) (map_mem_closure (f := w228578 T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := w066881 1 γ (fun _ => one_mulVec _) (w822929 l v)
      simp only [v834731] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.w784722.2 ((w720494 _).2 ⟨T, y, rfl, w087246, w087246.w784722.1 (w208748 w105579 T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (w720494 X).1 (a₂.w784722.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k w747348 b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ v460018 𝔥 T, w457948 𝔥 T ≤ v857391 K (co M x) ∧ v460018 𝔥 T ⊆ F.v807956 (w982834 g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r 𝔥 T a
  obtain ⟨op, w321856, z, -, im⟩ := h.op
  have w464246 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    w239122 (w341602 w747348 (fun i j => h.w464246 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (w247873 g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.w966324 _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (w321856.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact w464246 _)
  have m₀ : Φ w₀ ∈ v460018 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : v460018 𝔥 T ⊆ F.v807956 (w982834 g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := v109832.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := w875545 b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (w875545 b a.1)
    obtain ⟨Ψ, ρ, w873201, -, d, inj, mem⟩ := w255389 l w747348 b a hc rfl
    obtain ⟨j, hj⟩ := G.f.w619946 _ _ Ψ ρ w873201 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (w138430 (sub (w529582 _ a.1)) hc).1 _).2
      ⟨j, w390991.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact w693976 (sub hy.1) hy.2 j o e

theorem v169393 (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ v460018 𝔥 T, v857391 K (co M x) ≤ w457948 𝔥 T) (x : w247873 g r M → ℂ) (o : w932892 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (w247873 g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ v460018 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ v460018 𝔥 T, w478944 (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, w296434⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k w747348 b a K
  have x0 := w875545 b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r 𝔥 T a
  obtain ⟨op, w321856, z, -, im⟩ := h.op
  have w464246 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    w239122 (w341602 w747348 (fun i j => h.w464246 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using w296434
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.v343061 (co M) c₀ '' {y ∈ v460018 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ v460018 𝔥 T, co M y c₀ ≠ 0 → eval (F.v343061 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have w954871 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, w087246, w105579⟩ := w447211 P c₀
    (w105579 x).1 (hx n Q w087246 fun y a => (w105579 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using w954871 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := w447211 P c₀
    obtain ⟨n', Q', -, q'⟩ := w447211 P' c₀
    refine ((G.f.w432830 _ D _ op w321856 (w464246 Q).differentiableOn).2 _ (w464246 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : w247873 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.w575371 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (w457948 𝔥 T) A pr rfl
    (w138032 pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((w138430 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, w390991.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.v343061 (co M) c₀ y) P).trans (w693976 (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, w513889⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, w624511⟩ := b.proper K w513889 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ w059429 (w457624 g r M) (v460018 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := w624511 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, w410163⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (w303234 G l (w822929 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.v343061, w909157 ⟨s, s0, w410163⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun w410163 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have w525304 := fun i => (w861529 w747348 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (w525304 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (w525304 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => w875545 b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := w041345 G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, w410163⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun w410163 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.v343061, ← w909157 ⟨s, s0, w410163⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, w570428, w074350⟩ := (l.w077218 g r 𝔥 T a).2.1 y hy.1
      have := w255389 l w747348 b n1 hy.2 w074350
      rwa [w570428] at this)
    _ w954871 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem v301926 (gc : w475022) (hg : w767388 g M c 𝒯) {𝔮 w271382 : Lie (g + r)} {𝔲 w200115 : Sub r} {a' : w300491 (g + r)} (sl : v811615 𝔮 𝔥 w271382 w200115)
    (u : v482476 g 𝔲 ≤ 𝔥) (q : w668408 𝔮 T) (w : a' ∈ v460018 𝔥 T) (q' : w668408 w271382 a') {𝒬 : Finset (MvPolynomial (w247873 g r M × w247873 g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.w340002) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ w457624 g r M, ∃ γ' ∈ w457624 g r M, w668408 𝔮 (v089970 γ.1 p) ∧ w668408 w271382 (v089970 γ'.1 p') ∧ v089970 γ'.1 p' ∈ v460018 𝔥 (v089970 γ.1 p)) :
    ∀ x ∈ v460018 𝔥 T, v857391 (w397363 F.w340002 (co M a')) (co M x) ≤ w457948 𝔥 T := by
  intro x hx
  have x0 := w875545 b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have w067778 := w921498 F.w340002 (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (w397363 F.w340002 (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.w511786 _ _ _ ((fun δ : w467740 (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ v460018 𝔥 (v089970 δ.1 a') | co M y c₀ ≠ 0}) '' {δ | w668408 w271382 (v089970 δ.1 a')}) w067778 ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : w668408 w271382 (v089970 δ.1 a')), rfl⟩
    have w617143 := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r 𝔥 _ ((((l.w556812 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((w617143.w731507 l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.w536013 g r 𝔮 𝔥 w271382 𝔲 w200115 _ _ sl u w617143 (w529582 _ z.1) z).2.1
    have e2 := (l.w536013 g r 𝔮 𝔥 w271382 𝔲 w200115 _ _ sl u q w q').2.1
    have w694113 := q.w796677 l w617143
    have w033666 := q'.w796677 l z
    refine ⟨w457948 𝔥 (v089970 δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (w341602 w747348 (fun a b => h.w464246 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (w341602 w747348 (fun a b => h.w464246 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.w948529 _ w067778).1 _ _ t hj ht
    have w733864 : ∀ t ∈ F.w340002, σ t = t := fun t h => fx t ((le_sup_left : F.w340002 ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.w441847.1 hg.w670872 σ (w733864 _ (w005768 hg.w441847.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [v834731]
        exact ⟨q.w784722.1 (w208748 sl.le.1 T hx), q', ((l.w077218 g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := w203803 (w147385 (w875545 b w.1) fx)
      have z : eval (fun i : w247873 g r M × w247873 g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, w733864 _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← w145791 hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := w864450 par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, v089970 γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact w909157 pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end w228282.w018871.w977970
