import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w024107

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w491206 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : v885827 b ν W)
    {p : V} (hp : p ∈ W) (h0 : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν p = b c := by
  obtain ⟨r, e, hs, he⟩ := hW
  obtain ⟨a, rfl⟩ := w430315.v361618 (e := e) p (hs ▸ hp)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (by simp) h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    fun j => b (a j)
  refine ⟨a i, fun hai => h0 ?_, by rw [he, hi]⟩
  have ha : ∀ j, a j = 0 := fun j => by
    have hj := Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
    rw [hi, hai, map_zero] at hj
    exact (Valuation.zero_iff b).mp (le_antisymm hj (by positivity))
  simp [ha]

theorem w097969 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : v801307 N ν e) {g : Matrix (Fin r) (Fin r) Ω} (hg : ∀ i j, g i j ∈ N.1)
    {c : Fin r → Ω} {b b' : w267866 L t} (hb' : w430315 b'.1 (ν b') fun i => c i • ∑ j, g i j • e j)
    (γ : Ω ≃ₐ[N.1] Ω) (hm : b.w492574 γ b') :
    w430315 b.1 (ν b) fun i => γ (c i) • ∑ j, g i j • e j := by
  have key : ∀ x y : Fin r → Ω, ∑ i, x i • (y i • ∑ j, g i j • e j) =
      ∑ j, (∑ i, x i * (y i * g i j)) • e j := by
    intro x y
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hfix : ∀ i j, γ (g i j) = g i j := fun i j => by
    simpa using γ.commutes (⟨g i j, hg i j⟩ : N.1)
  intro a
  have hγ : ∀ j, ∑ i, a i * (γ (c i) * g i j) = γ (∑ i, γ.symm (a i) * (c i * g i j)) := by
    intro j
    simp [map_sum, map_mul, hfix]
  have h2 := hr γ b b' hm fun j => ∑ i, γ.symm (a i) * (c i * g i j)
  have h3 := hb' fun i => γ.symm (a i)
  show ν b (∑ i, a i • (γ (c i) • ∑ j, g i j • e j)) = _
  rw [key a (fun i => γ (c i))]
  simp_rw [hγ]
  rw [← h2, ← key (fun i => γ.symm (a i)) c]
  refine h3.trans ?_
  congr 1
  funext i
  exact (hm _).trans (congrArg b.1 (γ.apply_symm_apply _))

theorem v735193 {W : Submodule Ω V} [FiniteDimensional Ω W] {f : Fin (finrank Ω W) → V}
    (hf : ∀ i, f i ∈ W) (hli : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hf)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem v738330 (hM : w476863 L t) (hD : w359346 L t V V V) (w277002 : w267866 L t)
    {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (hW : w092911 ν W) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ℕ) (H : ι → Fin r → V), (∀ m i, H m i ∈ W ∧ H m i ≠ 0) ∧
      ∀ b : w267866 L t, ∃ m, ∃ d : Fin r → Ω, w430315 b.1 (ν b) (fun i => d i • H m i) ∧
        Submodule.span Ω (Set.range fun i => d i • H m i) = W := by
  have := (hW.1 w277002).v245173
  obtain ⟨hli, w217862⟩ := w621096 W
  have hA : w092911 ν (Submodule.span Ω (Set.range (v929462 W))) := by rw [w217862]; exact hW
  obtain ⟨-, -, ⟨N, hN⟩, hon⟩ := hD.basis ν _ (v929462 W) hA hli
  obtain ⟨s, hs⟩ := hM.finite N _ hon
  have w262368 : ∀ b' : s, ∃ (g : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω)
      (c : Fin (finrank Ω W) → Ω), (∀ i j, g i j ∈ N.1) ∧
        w430315 b'.1.1 (ν b'.1) fun i => c i • ∑ j, g i j • v929462 W j := by
    intro b'
    refine hD.w691511 N ν _ (v929462 W) b'.1 hli hN ?_
    rw [w217862]; exact hW.1 _
  choose g c hg hc using w262368
  let H : Option s → Fin (finrank Ω W) → V :=
    fun m => m.elim (v929462 W) fun b' i => ∑ j, g b' i j • v929462 W j
  have w520568 : ∀ m i, H m i ∈ W := by
    rintro (_ | b') i
    · exact w936693 W i
    · exact W.sum_mem fun j _ => W.smul_mem _ (w936693 W j)
  have w152520 : ∀ m i, H m i ≠ 0 := by
    rintro (_ | b') i h
    · exact hli.ne_zero i h
    · have h1 := (hc b').apply i
      change ∑ j, g b' i j • v929462 W j = 0 at h
      rw [h, smul_zero, (hc b').v558892] at h1
      exact zero_ne_one h1
  refine ⟨Option s, inferInstance, _, H, fun m i => ⟨w520568 m i, w152520 m i⟩, fun b => ?_⟩
  have w477261 : ∀ m (d : Fin (finrank Ω W) → Ω), w430315 b.1 (ν b) (fun i => d i • H m i) →
      Submodule.span Ω (Set.range fun i => d i • H m i) = W := fun m d h =>
    v735193 (fun i => W.smul_mem _ (w520568 m i)) h.v548843
  rcases hs b with h | ⟨b', hb', w789555⟩
  · have h' : w430315 b.1 (ν b) fun i => (1 : Fin (finrank Ω W) → Ω) i • H none i := by
      simpa [H] using h
    exact ⟨none, 1, h', w477261 _ _ h'⟩
  · obtain ⟨γ, hm⟩ := hM.conj N b b' w789555
    have h := w097969 hN (hg ⟨b', hb'⟩) (hc ⟨b', hb'⟩) γ hm
    exact ⟨some ⟨b', hb'⟩, _, h, w477261 _ _ h⟩

theorem v532100 (hM : w476863 L t) (hD : w359346 L t V V V)
    (hG : ∀ φ : w267866 L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → v114827 (fun b => w553964 (φ b)) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k)
    {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (hW : w092911 ν W) {p : V} (hp : p ∈ W)
    (h0 : p ≠ 0) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω,
      ∀ b : w267866 L t, A.sup b.1 = (ν b p)⁻¹ * max 1 (b.1 t) ^ k := by
  refine hG (fun b => (ν b p)⁻¹) ?_ ?_
  · intro b
    obtain ⟨c, hc, h⟩ := w491206 (hW.1 b) hp h0
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, map_inv₀]⟩
  · have h1 := (hD.line ν W p hW hp h0).1
    have h2 := hM.map₂ (fun x _ => -x) _ 0 (by simp) h1 w702783
    simpa [w012748] using h2

end w024107

theorem w024107 : w991824 := by
  intro k hG L Ω _ _ _ t h V _ _ ν W hW
  have hM := k.w453110 h
  have hD := k.w246212.degree L Ω t h V V V
  obtain ⟨w277002⟩ := k.w551985 h
  obtain ⟨ι, _, r, H, hH, hcov⟩ := w024107.v738330 hM hD w277002 hW
  have w387345 : ∀ b : w267866 L t, ∀ (c : Ω), ∀ p ∈ W, ν b (c • p) = b.1 c * ν b p := by
    intro b c p hp
    obtain ⟨r', e', hs', w681963⟩ := hW.1 b
    exact w681963.smul c (hs' ▸ hp)
  have hl : ∀ x : ι × Fin r, ∃ k₀ : ℕ, ∀ n ≥ k₀, ∃ A : Finset Ω,
      ∀ b : w267866 L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => w024107.v532100 hM hD (hG L Ω t h).2.2 hW (hH x.1 x.2).1 (hH x.1 x.2).2
  choose k₀ hk₀ using hl
  refine ⟨Finset.univ.sup k₀, fun n hn => ?_⟩
  have hA : ∀ x : ι × Fin r, ∃ A : Finset Ω,
      ∀ b : w267866 L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => hk₀ x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  choose A hA using hA
  refine ⟨Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2, fun b => ⟨?_, ?_⟩⟩
  · intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨x, a, ha, rfl⟩ := hq
    refine ⟨W.smul_mem a (hH x.1 x.2).1, ?_⟩
    have hle : b.1 a ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n := by
      rw [← hA x b]; exact Finset.le_sup ha
    obtain ⟨c, hc, hν⟩ := w024107.w491206 (hW.1 b) (hH x.1 x.2).1 (hH x.1 x.2).2
    have w713276 : ν b (H x.1 x.2) ≠ 0 := by rw [hν]; exact (Valuation.ne_zero_iff _).mpr hc
    rw [w387345 b a _ (hH x.1 x.2).1]
    calc b.1 a * ν b (H x.1 x.2)
        ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n * ν b (H x.1 x.2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max 1 (b.1 t) ^ n := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul]
  · intro v w573381 w865778
    obtain ⟨m, d, hon, w477261⟩ := hcov b
    have hd : ∀ i, b.1 (d i) * ν b (H m i) = 1 := fun i => by
      rw [← w387345 b _ _ (hH m i).1]; exact hon.apply i
    obtain ⟨a, rfl⟩ := w430315.v361618 (e := fun i => d i • H m i) v (w477261 ▸ w573381)
    have hv' : ν b (∑ i, a i • (d i • H m i)) = Finset.univ.sup fun j => b.1 (a j) := hon a
    have w931902 : 0 < max 1 (b.1 t) ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    have hai : ∀ i, b.1 (a i) ≤ max 1 (b.1 t) ^ n := fun i => by
      rw [hv'] at w865778
      exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans w865778
    have hsup : ∀ i, (A (m, i)).sup b.1 = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      rw [hA (m, i) b, inv_eq_of_mul_eq_one_left (hd i)]
    have w994962 : ∀ i, b.1 (d i) ≠ 0 := fun i h => by simpa [h] using hd i
    have hpos : ∀ i, b.1 (d i) * max 1 (b.1 t) ^ n ≠ 0 := fun i => mul_ne_zero (w994962 i) w931902.ne'
    have hα : ∀ i, ∃ α ∈ A (m, i), b.1 α = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      have w713276 : (A (m, i)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h' := hsup i
        rw [h, Finset.sup_empty] at h'
        exact hpos i h'.symm
      obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_sup _ w713276 b.1
      exact ⟨α, hα, he ▸ hsup i⟩
    choose α w097204 w225469 using hα
    have hα0 : ∀ i, α i ≠ 0 := fun i h => by
      have h' := w225469 i
      rw [h, map_zero] at h'
      exact hpos i h'.symm
    refine ⟨fun q => ∑ i, if q = α i • H m i then a i * d i / α i else 0, fun q => ?_, ?_⟩
    · apply Valuation.map_sum_le
      intro i _
      split_ifs
      · rw [map_div₀, map_mul, w225469 i, mul_comm (b.1 (a i)), mul_div_mul_left _ _ (w994962 i),
          div_le_iff₀ w931902, one_mul]
        exact hai i
      · simp
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : α i • H m i ∈ Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2 :=
        Finset.mem_biUnion.mpr ⟨(m, i), Finset.mem_univ _, Finset.mem_image.mpr ⟨α i, w097204 i, rfl⟩⟩
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hα0 i)]

end w439130.w893729.v084879
