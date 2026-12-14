import P.M09808
import P.M44677

noncomputable section

namespace w439130.w902588.Pair.w596911

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w985732 {x : ℝ≥0} (h : w553964 x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [w553964] at h
  linarith

theorem w591882 {x : ℝ≥0} (h : 0 < w553964 x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [w553964] at h
  linarith

theorem w885111 (N : v752461 L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem w243493 {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem w717094 (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem v179990 (b : w267866 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem w694498 (b : w267866 L t) (a : L) : ∃ n : ℤ, w553964 (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (v179990 b a) (w985732 (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := w591882 (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, w094607]
      norm_num

theorem w535819 (hB : v696127 L t) (b : w267866 L t) (p : L[X]) :
    ∃ n : ℤ, w553964 (b.1 (aeval t p)) = n := by
  have := hB.w861047
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, w553964 (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [w094607]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := w694498 b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        w309752 ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, w299637]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem w289664 (hB : v696127 L t) (b : w267866 L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, w553964 (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := w535819 hB b r
  obtain ⟨n, hn⟩ := w535819 hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, w299637]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, w299637]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    w309752 ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), w012748, hm, hn]
  push_cast
  ring

theorem w737546 (N : v752461 L t) (b : w267866 L t) : b.v791575 N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, w553964 (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, w885111 N (inv_mem ht), by rw [map_inv₀, w012748, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, w885111 N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem w564447 (N : v752461 L t) {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  have e : ∀ w ∈ N.1, w553964 (b.1 w) = w553964 (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [w267866.v791575]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem w037252 (hB : v696127 L t) (hM : w476863 L t) (N : v752461 L t) (hN : N.1 = ⊥)
    (b : w267866 L t) : b.v791575 N = 1 := by
  obtain ⟨hpos, ⟨w, hw, w815067⟩, -⟩ := hM.w405995 N b
  obtain ⟨n, hn⟩ := w289664 hB b (w243493 (hN ▸ hw))
  have w143865 : (0 : ℝ) < n := by rw [← hn, w815067]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast w143865)
  exact le_antisymm (w737546 N b) (by rw [← w815067, hn]; exact hn1)

theorem w714047 : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem v666667 (hB : v696127 L t) : Normal L⟮t⟯ Ω := by
  have := w714047 (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem w311754 (hB : v696127 L t) (M : v752461 L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := v666667 hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem w581092 (hM : w476863 L t) {ι : Type} (s : Finset ι) (p : ι → w267866 L t → Prop)
    (h : ∀ i ∈ s, w181039 (p i)) : w181039 fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem w400655 (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : w267866 L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : w824133 N σ b = b.v791575 N := by
  classical
  rw [w824133, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem w896436 (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : w267866 L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : w824133 N σ b = 0 := by
  classical
  rw [w824133, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem w019380 (hM : w476863 L t) (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : w181039 fun b => w824133 N σ b = 0 := by
  obtain ⟨c, hc, w713276⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact w713276 (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr w713276, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine w896436 N σ fun w264725 => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← w717094 σ hlt, ← map_sub, w264725 _ (sub_mem hc (w885111 N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem w765618 (hB : v696127 L t) (hM : w476863 L t) (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : v752461 L t, ∀ b b', w267866.w694117 N' b b' → w824133 N σ b = w824133 N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (w311754 hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [w400655 N σ h, w400655 N σ (key.1 h)]
    exact w564447 N fun a ha => hs a (hNM ha)
  · rw [w896436 N σ h, w896436 N σ (mt key.2 h)]

theorem w932933 (hB : v696127 L t) (hM : w476863 L t) (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : v114827 (w824133 N σ) :=
  ⟨w765618 hB hM N σ, w019380 hM N σ hσ⟩

theorem w110073 (hM : w476863 L t) (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : w267866 L t) :
    0 ≤ w824133 N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [w400655 N σ h]
    exact (hM.w405995 N b).1.le
  · rw [w896436 N σ h]

end w439130.w902588.Pair.w596911
