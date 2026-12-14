import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

section
open Polynomial

theorem w676538 {V K K' : Type} [CommRing V] [IsDomain V] [Field K] [Field K']
    (s : V →+* K) (hs : Function.Injective s) (hV : V[X]) (hm : hV.Monic) (hK : K[X])
    (w430520 : hV.map s = hK) (i : AdjoinRoot hK ≃+* K') (g : V[X])
    (hg : g.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = 0) : hV ∣ g := by
  have key : ∀ r : V[X], r.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = i (AdjoinRoot.mk hK (r.map s)) := by
    intro r
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ r ((algebraMap K (AdjoinRoot hK)).comp s)
      (i : AdjoinRoot hK →+* K') (AdjoinRoot.root hK)).symm
  have w547274 : i (AdjoinRoot.mk hK (hV.map s)) = 0 := by
    rw [w430520, AdjoinRoot.mk_self, map_zero]
  have hr : i (AdjoinRoot.mk hK ((g %ₘ hV).map s)) = 0 := by
    rw [← key]
    have h2 := Polynomial.modByMonic_add_div g hV
    have h3 : g %ₘ hV = g - hV * (g /ₘ hV) := eq_sub_of_add_eq h2
    rw [h3, Polynomial.eval₂_sub, Polynomial.eval₂_mul, hg, key hV, w547274, zero_mul, sub_zero]
  have hdvd : hK ∣ (g %ₘ hV).map s := by
    rw [← AdjoinRoot.mk_eq_zero]
    exact (map_eq_zero_iff i i.injective).mp hr
  have hlt : ((g %ₘ hV).map s).degree < hK.degree := by
    rw [← w430520, Polynomial.degree_map_eq_of_injective hs, Polynomial.degree_map_eq_of_injective hs]
    exact Polynomial.degree_modByMonic_lt g hm
  have h0 : g %ₘ hV = 0 := by
    have := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
    exact (Polynomial.map_eq_zero_iff hs).mp this
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp h0

theorem w394648 (hC : w358198) (hE : w004435) (M : v827334)
    (Γ : w233111 M) (x : Γ.L) (hx : IsAlgebraic M.v760515 x) : ∃ c : M.v760515, algebraMap M.v760515 Γ.L c = x := by
  by_contra w713276
  simp only [not_exists] at w713276
  have hint : IsIntegral M.v760515 x := hx.isIntegral
  have hirr : Irreducible (minpoly M.v760515 x) := minpoly.irreducible hint
  have w295639 : (minpoly M.v760515 x).Monic := minpoly.monic hint
  have hsep : (minpoly M.v760515 x).Separable := PerfectField.separable_of_irreducible hirr
  have w795580 : 2 ≤ (minpoly M.v760515 x).natDegree := by
    have h1 : (minpoly M.v760515 x).natDegree ≠ 1 := fun h => by
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      exact w713276 c hc
    have h0 : 0 < (minpoly M.v760515 x).natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨h, hh, -, w844297⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2
      (Polynomial.map_surjective _ IsLocalRing.residue_surjective (minpoly M.v760515 x))) w295639
  obtain ⟨K', _, i, huniq⟩ := hE M Γ h w844297 (by rw [hh]; exact hirr)
  have hcomp := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.w069986).1
  let s : Γ.V →+* M.K := Γ.V.subtype
  let β : M.O →+* Γ.V := (algebraMap M.O M.K).codRestrict Γ.V Γ.base
  have w168988 : s.comp β = algebraMap M.O M.K := RingHom.ext fun _ => rfl
  have w789475 : Γ.ρ.comp β = (algebraMap M.v760515 Γ.L).comp (IsLocalRing.residue M.O) :=
    RingHom.ext fun a => Γ.const a
  have w108657 : (h.map β).Monic := w844297.map β
  have w430520 : (h.map β).map s = h.map (algebraMap M.O M.K) := by rw [Polynomial.map_map, w168988]
  have w144538 : (h.map β).map Γ.ρ = (minpoly M.v760515 x).map (algebraMap M.v760515 Γ.L) := by
    rw [Polynomial.map_map, w789475, ← Polynomial.map_map, hh]
  let ev : Γ.V[X] →+* K' := Polynomial.eval₂RingHom
    ((i : AdjoinRoot (h.map (algebraMap M.O M.K)) →+* K').comp ((AdjoinRoot.of _).comp s))
    (i (AdjoinRoot.root _))
  have w049121 : ∀ g ∈ RingHom.ker ev, h.map β ∣ g := fun g hg =>
    w676538 s Subtype.val_injective _ w108657 _ w430520 i g hg
  have w000881 : ∀ v : Γ.V, ev (C v) = i (AdjoinRoot.of _ v.1) := fun v => by
    show Polynomial.eval₂ _ _ (C v) = _
    rw [Polynomial.eval₂_C]
    rfl
  have w432456 : ((minpoly M.v760515 x).map (algebraMap M.v760515 Γ.L)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨q, hq⟩ : ∃ q,
      q = (minpoly M.v760515 x).map (algebraMap M.v760515 Γ.L) /ₘ (Polynomial.X - Polynomial.C x) :=
    ⟨_, rfl⟩
  have hpq : (Polynomial.X - Polynomial.C x) * q = (minpoly M.v760515 x).map (algebraMap M.v760515 Γ.L) := by
    rw [hq]; exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr w432456
  have w255491 : q.eval x ≠ 0 := by
    have h0 : Polynomial.eval₂ (algebraMap M.v760515 Γ.L) x (minpoly M.v760515 x) = 0 := by
      rw [← Polynomial.aeval_def]; exact minpoly.aeval M.v760515 x
    have h1 := hsep.eval₂_derivative_ne_zero (algebraMap M.v760515 Γ.L) h0
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hpq] at h1
    simpa [Polynomial.derivative_mul] using h1
  have w577688 : 1 ≤ q.natDegree := by
    rw [hq, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C x),
      Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C]
    omega
  let φ : Γ.V[X] →+* Γ.L[X] := Polynomial.mapRingHom Γ.ρ
  have w744408 : ∀ v : Γ.V, Γ.ρ v = 0 → φ (C v) = 0 := fun v w573381 => by
    simp [φ, w573381]
  have w069524 : ∀ g ∈ RingHom.ker ev, ∃ t, φ g = (minpoly M.v760515 x).map (algebraMap M.v760515 Γ.L) * t :=
    fun g hg => by
      obtain ⟨t, rfl⟩ := w049121 g hg
      exact ⟨φ t, by rw [map_mul]; exact congrArg (· * φ t) w144538⟩
  let J₁ : Ideal Γ.V[X] := RingHom.ker ((Polynomial.evalRingHom x).comp φ)
  let J₂ : Ideal Γ.V[X] := Ideal.comap φ (Ideal.span {q})
  have hW : ∀ J : Ideal Γ.V[X], RingHom.ker ev ≤ J → (1 : Γ.V[X]) ∉ J →
      (∀ v : Γ.V, Γ.ρ v = 0 → C v ∈ J) → ∃ W : ValuationSubring K',
        (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) ∧ ∀ g ∈ J, ev g ∈ W.nonunits := by
    intro J w513829 h1 w413845
    have hI : Ideal.map ev.rangeRestrict J ≠ ⊤ := by
      intro htop
      apply h1
      have hc := Ideal.comap_map_of_surjective' ev.rangeRestrict ev.rangeRestrict_surjective J
      rw [htop, Ideal.comap_top, RingHom.ker_rangeRestrict, sup_eq_left.mpr w513829] at hc
      rw [← hc]
      exact Submodule.mem_top
    obtain ⟨W, w511750, w041106⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hmem : ∀ g ∈ J, ev g ∈ W.nonunits := fun g hg =>
      w041106 ⟨ev.rangeRestrict g, Ideal.mem_map_of_mem _ hg, rfl⟩
    refine ⟨W, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, hmem⟩
    · by_contra w118556
      have hn : f⁻¹ ∈ Γ.V.nonunits := Γ.V.inv_mem_nonunits_iff.mpr (Or.inr w118556)
      have hinv : f⁻¹ ∈ Γ.V := Γ.V.mem_of_valuation_le_one _ (Γ.V.mem_nonunits_iff.mp hn).le
      have w401770 : Γ.ρ ⟨f⁻¹, hinv⟩ = 0 := (hcomp _).mpr (Γ.V.mem_nonunits_iff.mp hn)
      have h2 := hmem _ (w413845 _ w401770)
      rw [w000881] at h2
      have w029106 : f ≠ 0 := fun h0 => w118556 (h0 ▸ Γ.V.zero_mem)
      have hmul : i (AdjoinRoot.of _ f) * i (AdjoinRoot.of _ f⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ w029106, map_one, map_one]
      have hinv' : i (AdjoinRoot.of _ f⁻¹) = (i (AdjoinRoot.of _ f))⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv', W.inv_mem_nonunits_iff] at h2
      rcases h2 with h2 | h2
      · rw [h2, zero_mul] at hmul
        exact zero_ne_one hmul
      · exact h2 hf
    · have h3 : ev (C ⟨f, hf⟩) ∈ W := w511750 ⟨C ⟨f, hf⟩, rfl⟩
      rwa [w000881] at h3
  have hJ₁ : RingHom.ker ev ≤ J₁ := fun g hg => by
    obtain ⟨t, ht⟩ := w069524 g hg
    show Polynomial.eval x (φ g) = 0
    rw [ht, Polynomial.eval_mul, w432456.eq_zero, zero_mul]
  have w328581 : RingHom.ker ev ≤ J₂ := fun g hg => by
    obtain ⟨t, ht⟩ := w069524 g hg
    show φ g ∈ Ideal.span {q}
    rw [ht, Ideal.mem_span_singleton, ← hpq]
    exact ⟨(Polynomial.X - Polynomial.C x) * t, by ring⟩
  obtain ⟨b, hb⟩ := Polynomial.map_surjective Γ.ρ Γ.w069986 (C (q.eval x)⁻¹ * q)
  have hb₂ : b ∈ J₂ := by
    show φ b ∈ Ideal.span {q}
    rw [Ideal.mem_span_singleton]
    exact Dvd.intro_left _ hb.symm
  have hb₁ : 1 - b ∈ J₁ := by
    show Polynomial.eval x (φ (1 - b)) = 0
    rw [map_sub, map_one]
    show Polynomial.eval x (1 - b.map Γ.ρ) = 0
    rw [hb, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ w255491, sub_self]
  obtain ⟨W₁, hW₁, hn₁⟩ := hW J₁ hJ₁ (by
    show Polynomial.eval x (φ 1) ≠ 0
    rw [map_one, Polynomial.eval_one]
    exact one_ne_zero) (fun v w573381 => by
      show Polynomial.eval x (φ (C v)) = 0
      rw [w744408 v w573381, Polynomial.eval_zero])
  obtain ⟨W₂, hW₂, hn₂⟩ := hW J₂ w328581 (by
    show φ 1 ∉ Ideal.span {q}
    rw [map_one, Ideal.mem_span_singleton]
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
    omega) (fun v w573381 => by
      show φ (C v) ∈ Ideal.span {q}
      rw [w744408 v w573381]
      exact Ideal.zero_mem _)
  obtain rfl := huniq W₁ W₂ hW₁ hW₂
  have hsum := W₁.nonunits.add_mem (hn₁ _ hb₁) (hn₂ _ hb₂)
  rw [← map_add, sub_add_cancel, map_one, ValuationSubring.mem_nonunits_iff, map_one] at hsum
  exact lt_irrefl _ hsum

end

theorem w667586 : w177027 := by
  intro hC hG hE M Γ
  exact ⟨(hG M Γ).2.1, fun x hx => w394648 hC hE M Γ x hx⟩

end w439130.w285463
