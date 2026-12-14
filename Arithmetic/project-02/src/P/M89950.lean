import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w852342

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w046115 (b : w267866 L t) : ∃ u : Ω, u ≠ 0 ∧ w553964 (b.1 u) = 1 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · have ht : b.1 t ≠ 0 := by
      intro h1
      rw [h1] at h
      simp [w553964] at h
    refine ⟨t⁻¹, inv_ne_zero ((Valuation.ne_zero_iff _).mp ht), ?_⟩
    · have e := w129929 (b.1 t) (-1)
      rw [← map_zpow₀, zpow_neg_one, h] at e
      rw [e]
      norm_num
  · refine ⟨t - algebraMap L Ω c, fun h0 => ?_, hc⟩
    rw [h0, map_zero] at hc
    simp [w553964] at hc

theorem w534831 (hm : w476863 L t) (b : w267866 L t) (c : Ω) : ∃ q : ℚ, w553964 (b.1 c) = q := by
  obtain ⟨u, -, hu1⟩ := w046115 b
  obtain ⟨N, -, hN, -⟩ := hm.level ⟨⊥, inferInstance⟩ {c, u}
  obtain ⟨-, -, hint⟩ := hm.w405995 N b
  obtain ⟨m, hm'⟩ := hint u (hN u (by simp))
  obtain ⟨n, hn⟩ := hint c (hN c (by simp))
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm'
    rw [hu1] at hm'
    norm_num at hm'
  refine ⟨n / m, ?_⟩
  push_cast
  rw [hn, eq_div_iff hm0]
  calc (n : ℝ) * b.v791575 N * m = n * (m * b.v791575 N) := by ring
    _ = n := by rw [← hm', hu1, mul_one]

theorem w545368 (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * q := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

end w852342

theorem w852342 : w196104 := by
  intro k hMul hV hG L Ω F _ _ _ _ _ _ t h X b S M hM
  have w502752 : S.w591428 := k.connect L Ω F b.1 (k.v830802 h b) X S M (k.v034729 h X hM)
  have w734129 := k.loc.coord L Ω F t h X b S M hM
  have hlen : ∀ β ∈ S.v259673, ∃ q : ℚ, 0 < q ∧ M.v725453 β = q := by
    intro β hβ
    obtain ⟨c, hc⟩ := ((k.v508934 h hM).w321506 (S.w224517 β).1).2 (M.par β)
    obtain ⟨q, hq⟩ := w852342.w534831 (k.w453110 h) b c
    have hl : M.v725453 β = q := by rw [← hq, ← hc]; rfl
    refine ⟨q, ?_, hl⟩
    have := ((w734129 β).2.2.2 hβ).1
    rw [hl] at this
    exact_mod_cast this
  choose! lq hlq using hlen
  set w : S.w931005 → ℚ := fun β => 1 / lq β with hw
  have hw' : ∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β := by
    intro β hβ
    have hβ' : S.w224517 β ∈ S.v259673 := S.w093545.mpr hβ
    refine ⟨one_div_pos.mpr (hlq β hβ).1, ?_⟩
    have e : (lq (S.w224517 β) : ℝ) = lq β := by
      rw [← (hlq _ hβ').2, ← (hlq _ hβ).2]
      exact ((w734129 β).2.2.2 hβ).2
    have e' : lq (S.w224517 β) = lq β := by exact_mod_cast e
    simp only [hw, e']
  have w881154 : ∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ w076709 M G ∧
      w157548 M G = 0 ∧ ∀ i, w246623 M G i = n * e i := by
    intro e he
    have w681963 : ∑ i, (e i : ℚ) = 0 := by exact_mod_cast he
    obtain ⟨hh, w502788⟩ := hG L S w (fun i => (e i : ℚ)) w502752 hw' w681963
    set r : S.w931005 → ℚ := fun β => (hh (S.w224517 β).1 - hh β.1) * w β with hr
    set n : ℕ := (∏ i, (hh i).den) * ∏ β ∈ S.v259673, (r β).den with hn
    have w143865 : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (hh i).den_pos)
      (Finset.prod_pos fun β _ => (r β).den_pos)
    have hH : ∀ i, ∃ z : ℤ, (z : ℚ) = n * hh i := fun i =>
      w852342.w545368 _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    choose H hH using hH
    have hK : ∀ β, ∃ z : ℤ, β ∈ S.v259673 → (z : ℚ) = n * r β := by
      intro β
      by_cases hβ : β ∈ S.v259673
      · obtain ⟨z, hz⟩ := w852342.w545368 (r β) (n := n)
          (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun β => (r β).den) hβ) _)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => absurd h' hβ⟩
    choose w261621 hK using hK
    obtain ⟨u, hu0, hu1⟩ := w852342.w046115 b
    have hs : ∀ i, w553964 (b.1 (u ^ H i)) = H i := by
      intro i
      rw [map_zpow₀, w129929, hu1, mul_one]
    have w721173 : ∀ β ∈ S.v259673, w553964 (b.1 (u ^ H (S.w224517 β).1)) - w553964 (b.1 (u ^ H β.1)) =
        w261621 β * M.v725453 β := by
      intro β hβ
      rw [hs, hs, (hlq β hβ).2]
      have w308160 : lq β ≠ 0 := (hlq β hβ).1.ne'
      have key : ((H (S.w224517 β).1 : ℚ) - H β.1) = (w261621 β : ℚ) * lq β := by
        rw [hH, hH, hK β hβ]
        simp only [hr, hw]
        field_simp
      have := congrArg (fun q : ℚ => (q : ℝ)) key
      push_cast at this
      exact this
    obtain ⟨w406549, w037184, w240261⟩ := hV L Ω F t h X b S M hM (fun i => u ^ H i) w261621
      (fun β => (u ^ H β.1) • if β ∈ S.v259673 then M.par β ^ w261621 β else 1)
      (fun i => zpow_ne_zero _ hu0) w721173 (fun β => rfl)
    · refine ⟨n, _, w143865, w406549, w037184, fun i => ?_⟩
      rw [(w240261 i).2]
      have key : ((-∑ β ∈ S.v259673 with β.1 = i, w261621 β : ℤ) : ℚ) =
          ((n * e i : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun β hβ => hK β (Finset.mem_filter.1 hβ).1), ← w502788 i,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hr]
        ring
      exact_mod_cast key
  refine ⟨w881154, fun e c he w713276 => ?_⟩
  obtain ⟨i0, w802658⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact w713276 (funext fun i => not_not.mp fun h' => hc ⟨i, h'⟩)
  have hpos : 0 < e i0 := lt_of_le_of_ne (he i0) (Ne.symm w802658)
  set f : S.ι → ℤ := fun i => 1 - if i = i0 then (Fintype.card S.ι : ℤ) else 0 with hf
  have w596599 : ∑ i, f i = 0 := by
    simp [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨n1, w979360, hn1, w417284, w110546, hv1⟩ := w881154 f w596599
  have hm := ((hMul L Ω F t h X b S M hM).2 w979360 w417284).1 (c.toNat : ℤ)
  refine ⟨(c - c.toNat * (n1 * (1 - Fintype.card S.ι))).toNat, w979360 ^ (c.toNat : ℤ), hm.1, ?_,
    fun n hn i => ?_⟩
  · rw [hm.2.1, w110546, smul_zero]
  · rw [(hm.2.2 i).2.1, hv1 i]
    have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    have hc1 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
    have w258206 : (1 : ℤ) ≤ n1 := by exact_mod_cast hn1
    have w429416 := he i
    have w143865 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    by_cases hi : i = i0
    · have hfi : f i = 1 - Fintype.card S.ι := by simp [hf, hi]
      rw [hfi]
      have hn' : c - c.toNat * (n1 * (1 - Fintype.card S.ι)) ≤ (n : ℤ) :=
        le_trans (Int.self_le_toNat _) (by exact_mod_cast hn)
      have hp : 0 < e i := hi ▸ hpos
      have h1 : (n : ℤ) * 1 ≤ n * e i := mul_le_mul_of_nonneg_left (by omega) w143865
      linarith
    · have hfi : f i = 1 := by simp [hf, hi]
      rw [hfi]
      have h1 : (0 : ℤ) ≤ n * e i := mul_nonneg w143865 w429416
      have h2 : (c.toNat : ℤ) * 1 ≤ c.toNat * n1 := mul_le_mul_of_nonneg_left w258206 hc1
      linarith

end w439130.w893729.v084879
