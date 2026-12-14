import P.M64888

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040
open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w407103 : w885228 := by
  intro pl V hF cg w774495 lm ⟨c₁, w525304, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν w934459 hmo hgen hg h₀ h₁ hodd w775088 ⟨κ, hκ, w427857, w613610⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using w427857 ∅
  have hn : 0 ≤ ∑ l ∈ S, v558972 l := Finset.sum_nonneg fun l _ => (P.w285094 l).le
  have w513829 : 0 ≤ (J : ℝ) * (B + v341924 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, v558972 l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) v558972 fun l _ =>
      ⟨(P.w285094 l).le, fun _ => (P.w977503 l).le.trans (Real.one_le_exp (P.w285094 l).le)⟩
    have w489167 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have w223984 := hz l hl ()
      rw [← P.size] at w223984
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have w501625 := l.add_le (z ()) (P.π l - z ())
      have w822701 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right w223984.le] at y2
      rw [add_sub_cancel, w822701] at w501625
      exact le_antisymm y2 ((le_max_iff.1 w501625).resolve_right w223984.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans w489167, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.v585129 l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans w489167, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * v558972 l))) →
          (∀ w ∈ v673867 n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, w652623 v l → ⇑v = Val.v115716 β →
            w767388 β X b (v673867 n₀ n₁) (v481252 e c) (ν l).ν ∧ w739545 v X n₀ n₁ (v481252 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, w573381, ht, ev, w752278⟩ := w613610 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have w731638 := w774495 F K n C X s N g _ b l _ G w934459 hgen hg (fun w => w622321 h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) w934459.branch hgen hg (fun w => w622321 h₀ h₁)
      (by simp [v673867]) w775088 (fun w hw => (g1 w (w622321 h₀ h₁ hw)).2) w731638 w573381 ht ev w752278
    have lq : l q < 1 := hq'' l hl ▸ P.w977503 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨w456038, w475049, w303567⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨w456038, fun v β w573381 hβ => ⟨w475049 v β w573381 hβ, w827622 w573381.1 (b := b) ((w573381.v277543 q).2 lq).le (ν l).w206267
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (w731638 v β w573381 hβ).w305471 _ (by simp [v673867]))
      (hβ ▸ (w475049 v β w573381 hβ).w305471 _ (by simp [v673867])) (by simpa only [map_pow] using w303567 v w573381)
      (g2 n₀ n₁ h₀ h₁ hodd q v w573381 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * v558972 l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.w285094 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have w489167 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) := fun w => by
    have w223984 := w427857 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (w489167 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (w489167 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v w573381 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.w762185 w687479 v (w448604 w573381.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l w934459 hmo (by omega) hodd w573381 hβ hq
    (hq'' l hl ▸ P.w977503 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β w573381 hβ).1, ((h3 l hl).2 v β w573381 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.w144029, hγ, w775088 w hw i γ hγ]

end w439130.w618655
