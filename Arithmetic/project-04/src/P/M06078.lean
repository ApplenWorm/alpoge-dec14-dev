module
public import P.M60600
public import P.M53344
public import P.M75586
public import P.M59035
public import P.M03569
public import P.M83530
public import P.M06979
public import P.M29589
public import P.M57173
public import P.M65979

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w688638 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma w474710 {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), w698702 q u = 0 → w698702 q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (w698702 q j = 0 ∧ w698702 q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := w552000 j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [w658758, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [w950350 j]

theorem w396945 (hT : w434199) (w462405 : w329416) (w887421 : w565142)
    (w282145 : w101740) (hL : w860681) : w597076 := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ w214667 w194282 hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have w285351 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have w767044 : 0 ≤ h := hh ▸ add_nonneg (w552000 _) (w552000 _)
  have w463900 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, w204972, w540280, w608665⟩ := w474710 (w420111 W₁)
  obtain ⟨w188269, u₂', hu₂, w220282, w026242, w169091⟩ := w474710 (w420111 W₂)
  have hx : ∀ k, (![u₁, u₁', w188269, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', w188269, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases w791913 w282145 _ hx h w767044 hsum p hp with w421260 |
    ⟨w961547, l, q, hl, w356582, w159769, w225285, w894817, w491648, hq, w472461⟩
  · exact w421260
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, w547309, w537358, -, -, -, he, hτ, -, hlift⟩ :=
    w462405 F W₁ W₂ σ₀ p hΔ₁ w214667 w961547
  subst w547309 w537358
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, w214667]
  have w220168 : l % 3 = 1 := by omega
  have w040100 : l % 4 = 1 := by omega
  have hj : ∀ i, (w420111 (W i) = 0 ∧ l % 3 = 1) ∨ (w420111 (W i) = 1728 ∧ l % 4 = 1) ∨
      (w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧
        w698702 q (w420111 (W i) - 1728) = 0) := by
    intro i
    have key : w420111 (W i) = 0 ∨ w420111 (W i) = 1728 ∨
        (w698702 q (w420111 (W i)) = 0 ∧ w698702 q (w420111 (W i) - 1728) = 0) := by
      fin_cases i
      exacts [w608665 q (w472461 0) (w472461 1), w169091 q (w472461 2) (w472461 3)]
    by_cases h0 : w420111 (W i) = 0
    · exact Or.inl ⟨h0, w220168⟩
    by_cases h1 : w420111 (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, w040100⟩)
    rcases key with w918091 | w860464 | hu
    exacts [absurd w918091 h0, absurd w860464 h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, w150613⟩ := w767045 (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, w784983⟩ := w767045 (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, w841794, hψ⟩ := w967149 (W 0) (W 1) hΔ₁ w214667 p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ w150613 w784983 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det w961547 w841794
  obtain ⟨ρ, w277175, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, w833291, w242663, -⟩ := hτ 0
  obtain ⟨Λ₁, w424689, hτ₁, -⟩ := hτ 1
  have w221876 : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (w141894 (w194282 (ι.comp (algebraMap F L))) Λ₀ Λ₁ w833291 w424689 (τ 0) (τ 1) w242663 hτ₁ X)
  have w401770 : ρ ≠ 0 := by
    rintro rfl
    exact w221876 (by rw [← w277175, map_zero])
  obtain ⟨w₀, hw₀⟩ := w688638 (L := L) q
  obtain ⟨w571368, w001928⟩ := w811044 q l hl hq w₀ hw₀
  have w696798 := w007121 q l hl hq w₀ hw₀ w571368 w001928 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have w169087 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, w476782 l w σ ∧ True},
      w100872 p A N ρ (algebraMap F L (w420111 (W 0))) (algebraMap F L (w420111 (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [w150613 σ v, w784983 σ v]
    convert w573464 hT ι p w961547 W hΔ e he τ hτ hR ψ rfl w841794 ρ w277175 w401770 l hl w356582 w159769
      w491648 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have w137697 := w908380 w887421 ρ (algebraMap F L (w420111 (W 0))) (algebraMap F L (w420111 (W 1))) p N A hp
    hR.pos.1 hR.pole w401770 hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) w169087 1 w696798
  · rw [w428660, w428660, ← hh, hq] at w137697
    rw [w285351] at w894817 ⊢
    refine w840230 _ _ h p l hd hD w767044 hp.two_le w356582 w894817 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg w767044 (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have w311473 : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at w137697
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, w322423⟩ := hconj σ
    rw [w322423, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end w387988
