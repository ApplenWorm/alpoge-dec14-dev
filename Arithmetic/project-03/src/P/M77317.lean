module
public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module
open scoped nonZeroDivisors

theorem w613020.v479103 {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : w613020 K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem w549026 (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem w363984 (hP : w184954) (hR : w905763)
    (hW : w447024) (hA : w412454)
    (hS : w683904) (hC : w914791) : w105122 := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem w409882 (w937202 : v492185) (w528665 : w105122) (hCD : w134527)
    (w939350 : w681784) (w743437 : w143869) (w737560 : w090562) (w314142 : w766209)
    (w928854 : w337016) (w493937 : w653097) (w634891 : w156296) (w410011 : w179528)
    (hCS : w302603) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : w613020 K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        w707386 N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨w380176, w275217⟩ := w528665
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := w549026 K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (w380176 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG w477261 => ?_⟩
    have hD := w549026 K
    set D : ℝ := ((discr K).natAbs : ℝ) with w134855
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, w029106, lam, w605702, w858944, w159613⟩ := w939350 hCD K E N M hFG w477261 hnt
    obtain ⟨I, I₁, w230368, hI₁, hnorm, hint⟩ := w743437 hCD K E M f hFG hfM w029106
    obtain ⟨w244180, w766263⟩ := w737560 w937202 K E N M f lam I I₁ w029106 w605702 w230368 hnorm w858944 w159613
    obtain ⟨N', w094685, w423175⟩ := w314142 K E N f
    have w745764 : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton w029106, hE] at h1
      omega
    have w259076 : (w427673 M f).FG := hFG.map _
    have w487726 :
        Submodule.span K (w427673 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (w427673 M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [w427673]
      rw [hcoe, Submodule.span_image, w477261, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', w952561, I', C', w532387, w320015, w017805, w359864⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) w745764 N' (w427673 M f) w259076 w487726
    obtain ⟨w419398, w078144, w345829, hint', w392812, w011941⟩ := w532387
    obtain ⟨κ, w169478, w215941, w511750, w456188, -⟩ := w275217 K
    rw [hd] at w215941 w456188
    have hcard : Fintype.card ι = m := by
      rw [← w745764, Module.finrank_eq_card_basis b']
    obtain ⟨b, w055743, w807388, w774095, w946189⟩ := w493937 K E N M f κ N' b' w511750 hfM w029106 w423175 w419398
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have w800715 : ∀ a, lam ≤ 8 * Q * C' * w952561 a := by
      intro a
      have w630804 : b (some a) ∈ M := w774095 _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [w807388 a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => w423175 w (b (some a))
      obtain ⟨w, hw⟩ := w928854 K E N M Q f lam w456188 hfM w858944 w159613 (b (some a)) w630804 hsn t
      have ht := ht w
      rw [w807388 a] at ht
      have w974735 := (w392812 a w).2
      have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have w975611 : (0 : ℝ) ≤ C' := by linarith
    have w336326 : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have w119098 : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * w952561 a := by
      intro a w
      have h1 := w946189 a w
      have h2 := (w392812 a w).2
      have h3 := w858944 w
      have h4 := w800715 a
      have hla := w078144 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * w952561 a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * w952561 a) + κ * (8 * Q * C' * w952561 a) := by gcongr
        _ = C'' * w952561 a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at w244180 w766263
    subst w055743
    have w637352 := w634891 K E N b N' b' w952561 lam δ C' C'' w094685 w807388 w078144 w605702 w975611 (by linarith)
      w011941 w766263 hlift
    have w016253 := w410011 K E M b b' I₁ I' w774095 w807388 (fun a ha => hint a ((w230368 a).2 ha)) hint'
    rw [hcard] at w637352
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with w517777
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have w639553 : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have w821773 : 1 ≤ C := le_trans hδ1 w639553
    have w404331 : ∀ a : ι, C' * C'' ≤ C := by
      intro a
      have hm1 : (1 : ℝ) ≤ m := by
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hcard] at this
        exact_mod_cast this
      have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
        have : 0 ≤ C' * C'' := by positivity
        nlinarith
      have h2 : (m : ℝ) * C' * C'' ≤ C := by
        have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
        nlinarith
      linarith
    have w617854 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [w404331 a]
    have w921538 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [w404331 a]
    have hN := N.v479103
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam w952561, I₁ * I', C,
      ⟨w774095, ?_, ?_, ?_, ?_, ?_⟩, w821773, ?_, ?_⟩
    · rintro (_ | a)
      · exact w605702
      · exact w078144 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact w016253
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := w766263 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right w639553 (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := w858944 w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left w605702.le w821773
          linarith
      · refine ⟨?_, ?_⟩
        · change w952561 a / C ≤ N.toFun w (b (some a))
          have h1 := (w392812 a w).1
          have h2 := w094685 w (b (some a))
          rw [w807388 a] at h2
          have h3 : w952561 a / C ≤ w952561 a / C' :=
            div_le_div_of_nonneg_left (w078144 a).le (by linarith) (w617854 a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * w952561 a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (w921538 a) (w078144 a).le)
    · rintro (_ | a) w s
      · exact (w637352 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / w952561 a
        have h1 := (w637352 w s).2 a
        have h2 : C' * N.toFun w s / w952561 a ≤ C * N.toFun w s / w952561 a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (w617854 a) (hN w s)) (w078144 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' w169478 w215941 w320015
        w359864).2
      have w638233 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have w051336 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul w244180 w017805 w051336 (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' w169478 w215941 w320015
        w359864).1
      exact h

theorem w249348 (w937202 : v492185) (w528665 : w105122) (hCD : w134527)
    (w939350 : w681784) (w743437 : w143869) (w737560 : w090562) (w314142 : w766209)
    (w928854 : w337016) (w493937 : w653097) (w634891 : w156296) (w410011 : w179528)
    (hCS : w302603) : w095931 := by
  have w005232 := w409882 w937202 w528665 hCD w939350 w743437 w737560 w314142 w928854 w493937 w634891 w410011 hCS
  choose c hc using w005232
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG w477261 => ?_⟩
  have hD := w549026 K
  obtain ⟨ι, hι, b, lam, N₀, C, w418967, w821773, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG w477261
  obtain ⟨w774095, w605702, w882835, hint, w700477, w637352⟩ := w418967
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have w619423 : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ w619423, ?_⟩
  · rw [Basis.reindex_apply]; exact w774095 _
  · exact mul_pos (by linarith) (w605702 _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (w700477 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := w637352 (e.symm a) w s
    have hl := w605702 (e.symm a)
    rw [le_div_iff₀ hl] at h
    have w819175 : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h w819175
      _ = C ^ 2 * N.toFun w s := by ring
  · have w819175 : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ w819175 hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end w439130.w250134.w453766
