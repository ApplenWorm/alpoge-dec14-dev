module

public import P.M17872
public import P.M23067
public import P.M91135
public import P.M03106
public import P.M64312
public import P.M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w325189 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o) :
    w790130 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem w581928 {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem w628428 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} (v : ℤ) {X : w131897 → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.w602819 v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.w602819 v (X o)) := Loc.comp hX (e.w602819 v)
  have h1 := w883580.w340130 hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (w581928 e)
  have w667311 : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc w667311 w308160 (Nat.cast_nonneg _)
  linarith

theorem w841605 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : w889322 w (Box q)} {R D o z S S₁ w480636 : ℝ}
    (v : ℤ) (hr : v477383.w142918 S S₁ w480636) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : v542217 y R D o) :
    v542217 (e.v049779 v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * w480636) := by
  have w004267 : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := w004267 ▸ hr.w890057
  have hS : (100 : ℝ) ≤ S := hr.w414919
  have w807230 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hr.w458423
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w831488 : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := w272972 (e.w259327 v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have w629156 : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : w131897 → Box q, (e.v049779 v y).Y X = (v663963 (e.w381272 v) (e.w259327 v) y).Y X := by
      intro X
      have hconst : (fun o => e.w602819 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (v663963 (e.w381272 v) (e.w259327 v) y).Y X ⊞₂
          (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => e.w602819 v (X o)) = _
      rw [hconst, w246748, w357961.w903466.v171606, w357961.w903466.w360789]
    have h0 : v542217 (e.v049779 v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine w975957 h0 ?_ w629156 (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with w902749
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have w917482 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [w902749, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt w917482
    have w198819 : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have w790653 : N ≤ S₁ := by nlinarith
    have hH : ∀ X : w131897 → Box q, w369767 X → H (fun o => e.w602819 v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [w198819]
      exact w628428 e v hX.1 hz
    have ha := w927296 hr 1 (by simp; linarith) (e.w602819 v) (σ := N) hN1 w790653 hH (by linarith) hD' hc
    have hl : Real.log (N / w480636) ≤ 2 * Real.log S₁ := by
      have w128625 : 0 < N := by linarith
      have h1 : N / w480636 ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left w128625.le (by positivity : (0 : ℝ) < 1 / S₁) hr.w458423
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul w128625.ne' w807230.ne'] at h2
      have h3 := Real.log_le_log w128625 w790653
      linarith
    refine w975957 ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have w595136 : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / w480636)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem w017829 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ) {q : σ → ℕ} (v : ℤ) {X : w131897 → Box q} (hX : Loc X)
    (hT : w648824.w841544 sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, w032032 u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o)) ≤ 1 / sc.T := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w831488 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans w754179
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.w602819 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.v665726 w.w727006).range).mono (by positivity), ?_⟩
    rw [hconst, w246748, w357961.w903466.v171606, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with w902749
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [w902749, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have w198819 : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.w602819 v (X o)) ≤ N ^ 2 := by
      rw [w198819]
      simpa using w628428 e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.w602819 v (X o)) := Loc.comp hX (e.w602819 v)
    obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one w735590]; exact w857782) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have w128625 : 0 < N := by linarith
      have w587115 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (w198819 ▸ hM)
        rw [Real.log_pow, Real.log_rpow w735590] at h1
        push_cast at h1
        linarith
      have w157548 : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [w157548, Real.log_mul w128625.ne' w735590.ne']
      have w048902 : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [w357961.w903466.v039638]
      simpa using w590547

theorem w638687 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : w561867 Pl w776805 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, w551197 w sc (q α) (st α)) (hζ : ∀ α, w648824.w464626 (ζ α)) (v : ℤ) (hT : w648824.w841544 sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    w790130 (e.v049779 v (w889322.v361912 fun α => (ζ α).tow889322))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : w369767 fun o => e.w381272 v (X o) := w723595 (e.w259327 v) X hX
  have hc : ∀ α, w369767 fun o => e.w381272 v (X o) α := fun α =>
    ((w834876 (E := fun α o => e.w381272 v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := w017829 (w := w) e v hX.1 hT hM
  have hU : w032032 (w381257 Finset.univ u) (∑ _α : σ, sc.G) :=
    w134641 (r := fun x (a : ℝ) => w032032 x a) (IsRat.v665726 w.w727006).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have w563258 : dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => (ζ α).Y fun o => e.w381272 v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (w121177 _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU w563258
  refine ⟨w357961.w903466.box (w381257 Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (w357961.w903466.box (w381257 Finset.univ fun α => (ζ α).Y fun o => e.w381272 v (X o) α)
      ((1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o))) ≤ _
    refine (dist_triangle _ (w357961.w903466.box (w381257 Finset.univ u)
      ((1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o))) _).trans ?_
    have h1 := w357961.w075803.w966168 (w381257 Finset.univ u) p
      ((1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o))
    have h2 := w357961.w075803.w966168 ((1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o))
      (w381257 Finset.univ u) (w381257 Finset.univ fun α => (ζ α).Y fun o => e.w381272 v (X o) α)
    rw [w357961.w903466.w661912 _ (w381257 Finset.univ u), w357961.w903466.w661912 _ (w381257 Finset.univ _)] at h2
    have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) w735590.le
    linarith

end w920300.w502244
