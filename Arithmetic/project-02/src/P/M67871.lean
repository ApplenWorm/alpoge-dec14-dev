import P.M76444

noncomputable section

namespace w439130.w893729.v425721

namespace w343716

open Filter w902588 IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem v994837 (i : K →+* Ω) (b : w267866 L t) (a : K) :
    (⟨Ω, i, w691979 b.1⟩ : v359570 K).v ((⟨Ω, i, w691979 b.1⟩ : v359570 K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem v738565 (i : K →+* Ω) (S : Finset K) (b b' : w267866 L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S = v359570.v479243 ⟨Ω, i, w691979 b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, w691979 b.1⟩ : v359570 K).v ((⟨Ω, i, w691979 b.1⟩ : v359570 K).φ a)) =
    ⨆ a : S, (⟨Ω, i, w691979 b'.1⟩ : v359570 K).v ((⟨Ω, i, w691979 b'.1⟩ : v359570 K).φ a)
  congr 1
  funext a
  rw [v994837, v994837, h a a.2]

theorem w910801 (hM : w476863 L t) (i : K →+* Ω) (S : Finset K) :
    w181039 fun b : w267866 L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : w181039 fun b : w267866 L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem w243836 (hM : w476863 L t) (hU : w628161) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : v114827 fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) = Real.log (v359570.v479243 ⟨Ω, i, w691979 b'.1⟩ S)
    rw [v738565 i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := w910801 hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have w721042 := (hU K S S).1 ⟨Ω, i, w691979 b.1⟩
    obtain ⟨a, ha, he⟩ := w721042.2.2.2.2 ⟨s, hs⟩
    have hle := w721042.2.2.1 s hs
    rw [v994837, h1 s hs hs0, he, v994837] at hle
    have hsup : v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S = 1 := by
      rw [he, v994837]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem w987527 (i : K →+* Ω) (b : w267866 L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem w339567 (hU : w628161) (i : K →+* Ω) (b : w267866 L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (w034418.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) - w553964 (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have w713276 : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : w034418.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold w034418.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, w691979 b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      v359570.v479243 ⟨Ω, i, w691979 b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ w713276 fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 w713276
      rw [he, v994837]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (w322333 i (hU K ({s⁻¹} : Finset K) S).2 (w691979 b.1)).1
  have w313712 := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, w691979 b.1⟩).2.2.2.1 s⁻¹
  rw [v994837] at w313712
  have hpos : 0 < v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, w691979 b.1⟩).2.2.1 s hs
    rw [v994837] at this
    exact lt_of_lt_of_le (w987527 i b hs0) this
  rw [hsize, hcoe, hmul, w313712, Real.log_mul (w987527 i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold w553964
  ring

theorem w453110 (hA : w900823) (hU : w628161) : w338152 := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨w243836 hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, w000881⟩ := hf
    have he : (fun b : w267866 L t => f ⟨Ω, i, w691979 b.1⟩) = fun b =>
        Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) - Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T) :=
      funext fun b => w322333 i w000881 (w691979 b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (w243836 hM hU i S hS)
      (w243836 hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, w774950⟩ := hM.product _ hs'
    have hφ : v114827 fun b : w267866 L t =>
        Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) - w553964 (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (w243836 hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S)) =
        (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S) - w553964 (b.1 (i s⁻¹))) +
          fun b => w553964 (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.w327158.add _ _ hφ hψ, w774950, add_zero]
    unfold w034418.ht
    congr 1
    funext b
    exact (w339567 hU i b S hs hs0).symm

end w343716

theorem w894065 : w437757 := fun hA hU => w343716.w453110 hA hU

end w439130.w893729.v425721
