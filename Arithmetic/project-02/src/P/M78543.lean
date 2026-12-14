module
public import P.M09085
public import P.M65004
public import P.M82382

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]

theorem w404352 {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem w830853 {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := w404352 ha
  obtain ⟨q, rfl⟩ := w404352 hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem w108055 (V : ValuationSubring k) (r : V →+* w091031) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {w698452 yb : w084172}
    (h : w309741 x y (G.map (mapRingHom (algebraMap V k))))
    (hb : w309741 w698452 yb (G.map (mapRingHom r))) :
    ∃ R : v760493 k L w091031 w084172, R.w946951 = V ∧ (∀ a : V, R.w593247 a = r a) ∧ y ∈ R.W ∧
      R.v711957 x = w698452 ∧ R.v711957 y = yb ∧ R.w595652 x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have w723505 : G.Monic := monic_of_injective hinj h.monic
  have w695094 : (G.map (mapRingHom f)).natDegree = G.natDegree := w723505.natDegree_map _
  have w593707 : (G.map (mapRingHom r)).natDegree = G.natDegree := w723505.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let w091414 : V[X][Y] →+* w084172 :=
    (aevalAeval w698452 yb : w091031[X][Y] →ₐ[w091031] w084172).toRingHom.comp (mapRingHom (mapRingHom r))
  have w000881 : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have w353579 : ∀ u, w091414 u = aevalAeval w698452 yb (u.map (mapRingHom r)) := fun _ => rfl
  have w441061 : ∀ u, ev u = 0 → w091414 u = 0 := by
    intro u hu
    have w157548 := modByMonic_add_div u G
    have w245098 : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.w135402
      · rw [degree_map_eq_of_injective hinj, w695094]
        exact (degree_modByMonic_lt _ w723505).trans_eq (degree_eq_natDegree w723505.ne_zero)
      · have h1 := congrArg ev w157548
        rw [map_add, map_mul, hu, w000881 G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← w000881]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at w245098
    rw [← w157548, w245098, zero_add, map_mul, w353579 G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have w759481 : RingHom.ker ev.rangeRestrict ≤ RingHom.ker w091414 := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact w441061 u (congrArg Subtype.val hu)
  let ρ : A →+* w084172 := ev.rangeRestrict.liftOfSurjective hsurj ⟨w091414, w759481⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = w091414 u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have w887566 : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [w000881]; simp [hf]
  have w175523 : ∀ a : V, w091414 (C (C a)) = algebraMap w091031 w084172 (r a) := fun a => by
    rw [w353579]; simp
  have w320070 : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), w887566 a⟩
  have w749410 : ∀ a : V, ρ ⟨algebraMap k L a, w320070 a⟩ = algebraMap w091031 w084172 (r a) := fun a => by
    rw [← w175523, ← hρ]
    congr 1
    exact Subtype.ext (w887566 a).symm
  have w836084 : ∀ g : w084172, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := w830853 hb.w477668 g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, w353579]; exact hq
    · rw [hρ, hρ, w353579, w353579]
  have w269974 : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), w091414 u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set w239167 := G.map (mapRingHom f) with w654377
    set p' := p %ₘ w239167 with w603548
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p w239167)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have w543900 : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have w455759 : p'.degree < G.natDegree := by
      rw [← w695094]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact w543900 (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun w828903 => V.valuation ((p'.coeff w828903.1).coeff w828903.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with w839225
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with w072005
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [w072005, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have w573381 : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ w573381
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have w146387 : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [w353579] at h0
      have hz := hb.w135402 ?_ h0
      · have h2 := congrArg (fun P : w091031[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, w146387, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [w593707]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [w072005, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := w455759
    · rw [w000881, hQ, w072005, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := w830853 h.w477668 g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := w269974 p hp
    obtain ⟨c₂, w188269, hu₂, e₂⟩ := w269974 q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict w188269, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, w410659, w797648, hRA⟩ := w176335 V r hr hr₀ A ρ w320070 w749410 hL w836084
  have hres : ∀ u, ev u ∈ R.W ∧ R.v711957 (ev u) = w091414 u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [w000881]; simp
  have hy : ev Y = y := by rw [w000881]; simp
  have hxb : w091414 (C X) = w698452 := by rw [w353579]; simp
  have hyb : w091414 Y = yb := by rw [w353579]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨w072924, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at w072924 hyr
  rw [hyb] at hyr
  refine ⟨R, w410659, w797648, w072924, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, w593707, w695094]

end w439130.w250134
