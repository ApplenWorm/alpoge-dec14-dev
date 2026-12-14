import P.M19701
import P.M70009

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem w982799 (o : v119115) (hN : w795699) : w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => ∀ B z G' D',
    w706670 L t x B → w306008 L t B (D' + w418122) w859874 w418122 z → w081366 L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    w916388 ε e → w175802 L Ω G e M → B w859874 (M (.last _) - D) = B w859874 w859874 ∧
      B (v892529 K t) (M (.last _) - D) = B (v892529 K t) w859874 ∧ (∀ i : Fin (r + 1),
        B w859874 (M i.castSucc - D) = v791119 (Ω := Ω) ν ε i * B (v892529 K t) w859874 ∧ B (v892529 K t) (M i.castSucc - D) = 0) ∧
      ∀ a, w206673 ν P a ε → (∀ b : w267866 L t, b.1 a = 1 → ∀ V, w165908 b.1 V → v893965 w418122 V 1) →
        B w859874 w859874 - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, w265582, w733344, hT, hB, hG⟩ : w032377 ∧ w606030 ∧ w737261 ∧ w241845 ∧ w540232 ∧ w239289 :=
    ⟨o.k, o.w265582, o.gen, o.w881442, o.w287394, o.w018851⟩
  have := hK.closed
  have w544947 := k.w453110 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.w246212 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h ε e m M he hm hM
  have hf : w081366 L Ω B (v892529 K t) := by
    rw [v892529, v500975, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.w301740 _
  have top : ∀ N, B N (M (.last _) - D) = B N (w859874 - w418122) := fun N =>
    (w265582.w118672 L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (w265582.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (w733344 K V).1 (w859874 - w418122)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, w081366 L Ω B N → v791119 (Ω := Ω) ν ε i * B N (v892529 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ v791119 (Ω := Ω) ν ε i * B N (v892529 K t) + B N w418122 := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -w553964 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : w267866 L t => -w553964 (b.1 (m b i i)) :=
      funext fun b => by simp [w012748]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ w544947.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, w544947.w327158.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have w387513 : ∀ i : Fin (r + 1), B (v892529 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.w511031, hn.w461042] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.w441269, sub_zero], by rw [top, map_sub, hn.w461042, sub_zero], fun i => ⟨?_, w387513 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.w396091
    rw [hn.w441269, hI.symm w859874 (v892529 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(w265582.w118672 L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, w387513, mul_zero]
  have w570428 := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B w859874 w859874 + B w418122 w418122 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.w441269, hI.symm w418122 w859874]
    ring
  have t2 := hn.w396564
  have a2 := (two (.last r) _ w570428).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (v892529 K t), w387513, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.w857780]

theorem w918803 : w934357 := by
  intro o w302158 m768693 hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : w241845 ∧ w459188 ∧ w615236 ∧ w147634 := ⟨o.w881442, o.w225906, o.thin, o.flag⟩
  have hS := w982799 o hS L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.w246212 ha0
  obtain ⟨w217862, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', w681963⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := w302158 L Ω K t x hb hK _ _ G e w217862
  obtain ⟨M', hM'⟩ := w302158 L Ω K t x hb hK _ _ G e' w217862
  obtain ⟨p1, p2, w042049, w182631⟩ := hS ε e M hε he hM
  obtain ⟨w087246, w105579, w358612, -⟩ := hS 1 e' M' (by simp) w681963 hM'
  have s1 := (hT L Ω t hb _ ν h.w246212 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.w246212 1 (by simp)).2.1
  set δ := w180682 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : w081366 L Ω B (v892529 K t) := w013965 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have w169090 := hn.w169090
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have w190203 : (0 : ℝ) < q := hδ.trans_lt w094685
  have ev : ∀ N, B (w859874 + q • v892529 K t) N = B w859874 N + q * B (v892529 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (w859874 + q • v892529 K t) (w859874 + q • v892529 K t) = B w859874 w859874 + 2 * q * B (v892529 K t) w859874 := by
    rw [ev, hI.symm w859874, hI.symm (v892529 K t) (_ + _), ev, ev, hn.w511031, hI.symm w859874 (v892529 K t)]
    ring
  have Hc : B (w859874 + q • v892529 K t) (∑ i, (M i - D)) = B w859874 w859874 + (q + δ) * B (v892529 K t) w859874 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (w042049 i).1, (w042049 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B w859874 w859874 + 2 * q * B (v892529 K t) w859874 := by positivity
  have key := m768693 L Ω K t x hb hK B hI _ _ G e e' M M' D (w859874 + q • v892529 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h)
  · rw [HH, Hc] at key
    have w456038 : (B w859874 w859874 + (q + δ) * B (v892529 K t) w859874) ^ 2 ≤ (B w859874 w859874 + 2 * q * B (v892529 K t) w859874) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have w475049 := w182631 a hg ha
    have w303567 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B w859874 w859874 + 2 * q * B (v892529 K t) w859874 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have w824431 := mul_lt_mul_of_pos_right w423175 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at w824431
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [w087246, w105579]
      positivity
    · rw [(w358612 i).1, (w358612 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.w396091 N hN') (mul_nonneg w190203.le (hf N hN'))

end w439130.w893729.v024315.w386538
