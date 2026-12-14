import P.M16746
import P.M95208
import P.M67306
import P.M86469
set_option autoImplicit false
noncomputable section
namespace w258468.w402967.Y
open IntermediateField Set Module w258468.w935823.W w258468.w402967.V
open Fintype (card)
theorem w033404 (hT : w803620.w357598) (hC : w803620.w720146) (hS : w803620.w456900) (hD : w803620.w825979) (w589699 : w258468.w736967) : w258468.Y.w564082 := by
  refine ⟨_, fun s => w236842 rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht w654577 ⟨n, hz, hs, w930615, top, φ₀, w425015, h0⟩ w955580 hw hP gt nb
  classical
  have := w803620.w684624 k Ω
  obtain ⟨h1, h2⟩ := w204939.1 h0
  have h2 : H k z s (φ₀ * w930615) := h2 0
  have fg : w803620.v021549 k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert w930615))
  have w662402 : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, w575353, p1, p2, w042049⟩ := lead w662402 P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((w662402.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, w042049, x,
      fun z => w575353 (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨w127481, dω, φ₁, w143137, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, w934057, hc, w020604, w592866, w173738⟩ := w911475 j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic w127481))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have w269027 : GT.w909576 Ω (adjoin Ω (range c)) := by
    have := w803620.w684624 Ω F
    have h3 : GT.w909576 F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := w020604 a
      obtain ⟨β, h4, h5⟩ := w803620.w465195.w412853 (α a).toRingHom (adjoin F (range w))
      exact w803620.w465195.v224228 hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [w592866] at h3
    obtain ⟨j', h4⟩ := w803620.w465195.w057779 j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (w803620.w465195.w511741 _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have w807418 : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (w428092 (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := w067924 (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim w930615 z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, w747348, w583709⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (w807418 _ _ w747348).mono (by omega), (w807418 s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ w583709)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, w747348, w583709⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ w143137) p, ((w462571 (w807418 _ _ a1) m).mul (w807418 _ _ w747348)).mono l, (w807418 _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (w624951 k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (w428092 ((α a).restrictScalars k)).2 ((w462571 a2 m).mul w583709)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => w934057 a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← w934057 a]
      exact this
    · exact ⟨φ₀, w425015, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (w803620.w017923 z O)), (one_mul (z i)).symm ▸ (w922698 i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s w955580
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, w924294, hu, m, w370229⟩ := w083519 (K := adjoin Ω (range c)) ht w654577 (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (w803620.w465195.w981437 _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := w803620.w398686 ht hu
  have w914363 : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (w670583 (adjoin k (range z)) ((finite_range z).insert w930615) top).2
  have t0 : adjoin (adjoin k (range z)) {w930615} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, w575353, w485201, h5, -⟩ := v111333 h1 w425015
  have hb : H k z (s * s + s) (algebraMap _ R r * w930615) := by rw [w485201, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, w237790, w188036⟩ := w793289 w589699 hz hs (gen w575353 t0) hb n (x := fun o : Option _ => o.elim w930615 z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using w914363)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (w624951 k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := w924294 i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, w269027, hu, ?_, P0, ex ▸ w188036, Nat.add_le_add w914363 w237790⟩
  · rintro rfl
    exact w173738 fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, w370229]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end w258468.w402967.Y
