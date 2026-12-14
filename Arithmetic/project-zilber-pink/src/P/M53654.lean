module
public import P.M58418
public import P.M09036
public import P.M17243
public import P.M63088
public import P.M45132

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w993584.w436273
open w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w767109 {g : w566519} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : w440013 (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : w440013 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, w694113, w033666⟩ := h5 i
  refine ⟨e1, e2, w694113, fun w713276 => ?_⟩
  obtain ⟨l1, w079641⟩ := w033666 w713276
  have hlt : w484201 g i < w484201 g (i + 1) := by
    unfold w484201
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (w079641.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem w422186 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    w663863 (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [w663863]

theorem w423184 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : w663863 (n := n) p j α = w663863 p j' α') :
    j = j' ∧ α = α' := by
  unfold w663863 at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end w883580.Field.v690086.w993584.w436273

namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w213158 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
      (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843)
          ((w.v485645 p).v885041 (w464398 w p (fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843)
          ((w.v485645 p).v885041 (w464398 w p (fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * w484201 g (iA α) / (w147085 p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨w996749, -, w127870⟩ := v105279 hH
  refine ⟨max 10 w996749, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have w163655 : w996749 ≤ c₂ := (le_max_right _ _).trans hc₂
  have w645180 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := w658316 (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := w668561 (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := w635910 (L := L) c₂ cF
  obtain ⟨w319233, h₅⟩ := w576887 (L := L) c₂ cF w645180
  obtain ⟨c₆, h₆⟩ := w016114 (L := L) c₂ cF w645180
  refine ⟨max (max c₁ c₃) (max c₄ (max w319233 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.w536504
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w462591 : w319233 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have w857313 : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c w462591 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  have w254702 := h₆ c w857313 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  have w398159 := U.w033691 p hp
  have w318966 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).w509209
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w333015 : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).w654594.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ w857782 (by omega)).trans h3
  have w869705 : 0 < g.β := lt_of_lt_of_le (by positivity) w333015
  have w117014 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr w735590) (U.ctx p hp).eta
  let w462872 : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → w820567 κ Ps sc.n) → ℝ := fun pos =>
    (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843) (w349882 w p U.lv.w117843 pos st)
  let w353121 : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * w484201 g (iA α) / (w147085 p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have w424931 : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → w820567 κ Ps sc.n), Function.Injective pos →
      pos α₀ = w663863 w462872 j α₀ → w663863 w462872 (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (w663863 w462872 (j + 1) α₀)) + w353121 α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have w368823 : 4 ≤ w147085 p := by
      have w306891 := (hyp.w473136 p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((w563421 α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) w117014.le)
      have h4 : (4 : ℝ) ≤ (w147085 p : ℝ) := by simp only [w147085]; linarith
      exact_mod_cast h4
    have w200351 := (h₄ c hc₄ w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have w740422 : 0 ≤ 5 * w484201 g (iA α₀) / (w147085 p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg w869705.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, w979931, hhi⟩ : ∃ hi : ℝ, w440013 (g := w477810 g sc.T) (w652656 g σ sc.n iA w563421 S)
        (w663863 w462872 j α₀) (w663863 w462872 (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * w484201 g (iA α₀) / (w147085 p : ℝ) := by
      rcases Nat.eq_zero_or_pos (w740515 g (iA α₀) (w147085 p)) with h0 | h0
      · refine ⟨0, w436273.w767109 w200351 w869705 w117014 ?_ 0, w740422⟩
        rw [h0]
        simp [w484201]
      · exact ⟨_, w200351, (w700633 g (iA α₀) (w147085 p) w368823).2 h0⟩
    have w930558 : (U.ctx p hp).v886155 (w115894 (Ps := Ps) g sc.T sc.n q (w663863 w462872 (j + 1) α₀)) := by
      rw [w436273.w422186]
      exact h₁ c hc₁ w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (w115894 (Ps := Ps) g sc.T sc.n q (w663863 w462872 (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        w115894 (Ps := Ps) g sc.T sc.n q (w663863 w462872 j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have w463900 := (w398159.2 (w663863 w462872 j α₀)).2.2
    have hxy : w663863 w462872 j α₀ ≠ w663863 w462872 (j + 1) α₀ := fun h =>
      absurd (w436273.w423184 (n := sc.n) w462872 (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (w477810 g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg w869705.le w735590.le)
    have hd := w127870 c₂ w163655 cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ (U.ctx p hp) (w820567 κ Ps sc.n)
      (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl w398159
      hcard U.lv.w117843 (w369767.v206528 (E := fun o γ => U.lv.w117843 γ o) (E' := fun o α => V α o) U.lv.w802675) w254702
      (w663863 w462872 j α₀) (w663863 w462872 (j + 1) α₀) g.β hi (5 * w484201 g (iA α₀) / (w147085 p : ℝ)) hxy hσ w333015
      w979931 le_rfl hhi w740422 w930558 hsucc w463900 pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have w211779 : (w477810 g sc.T).β = g.β := rfl
    rw [w211779, hz] at hd
    simp only [F, w353121]
    linarith
  let w366333 : ℕ → Finset κ → κ → w820567 κ Ps sc.n := fun j M α =>
    if α ∈ M then w663863 w462872 (j + 1) α else w663863 w462872 j α
  have w850230 : ∀ j M, j < sc.n → Function.Injective (w366333 j M) := by
    intro j M hj α α' h
    simp only [w366333] at h
    split_ifs at h <;> exact (w436273.w423184 (n := sc.n) w462872 (by omega) (by omega) h).2
  have w523915 : ∀ j < sc.n, ∀ M : Finset κ, F (w366333 j ∅) ≤ F (w366333 j M) + ∑ α ∈ M, w353121 α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have w500772 : Function.update (w366333 j M) a (w663863 w462872 (j + 1) a) = w366333 j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [w366333]
      · simp [w366333, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : w366333 j M a = w663863 w462872 j a := by simp [w366333, ha]
    have hy : w663863 w462872 (j + 1) a ∉ Set.range (w366333 j M) := by
      rintro ⟨α, hα⟩
      simp only [w366333] at hα
      split_ifs at hα with w860583
      · obtain ⟨-, rfl⟩ := w436273.w423184 (n := sc.n) w462872 (by omega) (by omega) hα
        exact ha w860583
      · exact absurd (w436273.w423184 (n := sc.n) w462872 (by omega) (by omega) hα).1 (by omega)
    have h1 := w424931 j hj a (w366333 j M) (w850230 j M hj) hpa hy
    rw [w500772] at h1
    rw [Finset.sum_insert ha]
    linarith
  have w638347 : ∀ j ≤ sc.n, F (w366333 0 ∅) ≤ F (w366333 j ∅) + (j : ℝ) * ∑ α, w353121 α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := w523915 j (by omega) Finset.univ
      have h3 : w366333 j Finset.univ = w366333 (j + 1) ∅ := by
        funext α
        simp [w366333]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, w353121 α = (j : ℝ) * ∑ α, w353121 α + ∑ α, w353121 α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := w638347 sc.n le_rfl
  have h0 : w366333 0 ∅ = fun α => w663863 w462872 0 α := by
    funext α
    simp [w366333]
  have hn : w366333 sc.n ∅ = fun α => w663863 w462872 sc.n α := by
    funext α
    simp [w366333]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end w883580.Field.v690086.w993584
