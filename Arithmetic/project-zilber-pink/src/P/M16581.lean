module

public import P.M01207
public import P.M57832
public import P.M29879
import P.M61727
import P.M64699

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w560388.w646996
open w075803 w075803.w913560

section Frames
variable {n : ℕ}

theorem w631590 (Z : w536022 n → w453644) : v099498 (0 : w300491 v998482) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [v099498]

def w410939 (s : Finset (w036615 n)) (y : w300491 v998482) (Z : w536022 n → w453644) : w536022 n → w453644
  | (β, false) => if β ∈ s then Z (β, false) + y β.v153197 • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem w819448 (y : w300491 v998482) (Z : w536022 n → w453644) : w410939 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [w410939]

theorem w561079 (y : w300491 v998482) (Z : w536022 n → w453644) : w410939 Finset.univ y Z = v099498 y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [w410939, v099498]

theorem w976782 {s : Finset (w036615 n)} {β : w036615 n} (hβ : β ∉ s) (y : w300491 v998482) (Z : w536022 n → w453644) :
    w410939 (insert β s) y Z = w707443.w381272 (β, false) (β, true) (y β.v153197) (w410939 s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [w410939, w707443.w381272, hβ]
    · simp [w410939, w707443.w381272, h]
  · simp [w410939, w707443.w381272]

theorem w761848 {P : (w536022 n → w453644) → Prop} {y : w300491 v998482} {Z : w536022 n → w453644} (base : P Z)
    (step : ∀ V β, P V → P (w707443.w381272 (β, false) (β, true) (y β.v153197) V)) : P (v099498 y Z) := by
  have key : ∀ s : Finset (w036615 n), P (w410939 s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [w819448] using base) ?_
    intro β s hβ ih
    rw [w976782 hβ]
    exact step _ _ ih
  simpa [w561079] using key Finset.univ

def w615164 {A : Type} [CommRing A] (y : w300491 A) : (w536022 n → A) →+ (w536022 n → A) where
  toFun := v099498 y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [v099498]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [v099498, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem w855414 {A : Type} [CommRing A] (y : w300491 A) :
    Function.Surjective (w615164 (n := n) y) := by
  intro v
  refine ⟨v099498 (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show v099498 y (v099498 (-y) v) (β, false) = v (β, false)
    simp only [v099498, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem w607245 {β : w036615 n} : β.v153197 = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [w036615.v153197]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [w036615.v153197, this]

theorem w838611 (hn : 0 < n) (β : w036615 n) : β.v879376 < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [w036615.v879376] using hn
  · simp [w036615.v879376]

def v121985 (hn : 0 < n) (β : w036615 n) : Fin n := ⟨β.v879376, w838611 hn β⟩

def v918387 (s t : w036615 n → ℝ≥0) (α : w536022 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem w383210 (hn : 0 < n) (s t : w036615 n → ℝ≥0) :
    wt s t = w308083 (fun α => v121985 hn α.1) (v918387 s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, w308083, w939442, v121985, v918387, Fin.ext_iff]

theorem w803443 (hn : 0 < n) (s t : w036615 n → ℝ≥0) (β : w036615 n) (j : Fin n) :
    wt s t ((β, false), j) = w939442 (v121985 hn β) (s β) j := by
  simp [wt, w939442, v121985, Fin.ext_iff]

theorem w026550 (hn : 0 < n) (s t : w036615 n → ℝ≥0) (β : w036615 n) (j : Fin n) :
    wt s t ((β, true), j) = w939442 (v121985 hn β) (t β) j := by
  simp [wt, w939442, v121985, Fin.ext_iff]

theorem w406458 (s s' t t' : w036615 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem w006112 (ξ : ℝ≥0) (s t : w036615 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem w005382 (hn : 0 < n) {s t : w036615 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [w803443 hn, w939442] using congrFun h ((β, false), v121985 hn β)
    · simpa [w026550 hn, w939442] using congrFun h ((β, true), v121985 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem w049881 (hn : 0 < n) {s : w036615 n → ℝ≥0} (hs : ∀ β, s β = if w036615.v153197 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then w939442 (v121985 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [w803443 hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [w036615.v153197]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [w036615.v153197, this, w939442]
  · simp [wt]

end Weights

theorem w450643 {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] {Z : σ → w453644}
    (h : w678855.w889322 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  have hs := c.w350101 a 0
  rw [hc, e, ← hc, c.w551830, dist_self, w211882] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.w664480; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.w664480; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : w913560}

theorem w768427 : Tendsto (fun i => R.w195082 i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (w075803.w913560.w508728 (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, w913560.w195082]

theorem w184393 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(w075803.w913560.w508728 (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem w387061 : R.w300071 R.w195082 ∧ R.v115716 R.w195082 = 0 := by
  exact w075803.w913560.w341503 (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    w768427

theorem w557871 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.w300071 (fun i => t * R.J i) ∧ R.v115716 (fun i => t * R.J i) = t := by
  refine w075803.w913560.w341503 ?_ h2 (w184393 t)
  filter_upwards [(w768427 (R := R)).eventually (gt_mem_nhds h0),
    (w075803.w913560.w508728 (R := R)).eventually_gt_atTop 0] with i h1 w513829
  rw [div_lt_iff₀ w513829] at h1
  exact h1.le

theorem w094882 {u : v998482} (h : R.v860484 u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine w075803.w913560.v064218 (C := |C|) ?_
  filter_upwards [hC, (w075803.w913560.w508728 (R := R)).eventually_gt_atTop 0] with i hi w513829
  have w308160 : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) w513829.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg w308160, abs_of_pos w513829, div_le_iff₀ w513829]
  exact hl

theorem w627428 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (w075803.w913560.w508728 (R := R))

theorem w104817 {u : v998482} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.w195082 i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (w075803.w913560.w508728 (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.w195082 i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (w768427 (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (w075803.w913560.w508728 (R := R)).eventually_gt_atTop 0] with i h1 h3 w513829
  rw [div_lt_iff₀ w513829] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.w195082 i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.w195082 i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.w195082 i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log w513829, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem w815426 {X : w453644} (h : R.v322820 X R.w195082) (c : ℤ) : R.v721114 ((c : v998482) • X) := by
  intro ε hε
  refine w707443.w937337 h.v746011 _ ?_
  filter_upwards [w104817 (u := fun _ => c) (w627428 c) hε,
    (w075803.w913560.w508728 (R := R)).eventually_ge_atTop 1] with i hi w513829
  have e : |((c : v998482) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.w195082 i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.w195082 i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) w513829
    _ ≤ _ := hi

theorem w181798 {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (h : R.v490046 Z z)
    {α γ : σ} (w713276 : γ ≠ α)
    (u : v998482) : R.w045432 fun i => w514042 (w682678.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((w682678.map (Z α i)).prod (w682678.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.v305283 3).mono (fun i => w859181 _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := w628370 fun α => hl α i
  set P := w682678.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => w631431 (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let w249014 : (σ → ℤ) → ℤ := fun v => u i * v γ
  have w187845 : Measurable f := Measurable.of_discrete
  have w633267 : Measurable fa := Measurable.of_discrete
  have w149784 : Measurable w249014 := Measurable.of_discrete
  have e1 : w682678.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map w187845 hg]; rfl
  have e2 : w682678.map (Z α i) = P.map fa := by rw [Measure.map_map w633267 hg]; rfl
  have w694113 : w682678.map ((u • Z γ) i) = P.map w249014 := by rw [Measure.map_map w149784 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have w033666 : Q.map f = (Q.map fa).prod (Q.map w249014) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : w249014 = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      w075803.w150153.w311346 _ w713276.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, w694113]
  have t1 : w514042 (P.map f) (Q.map f) ≤ w514042 P Q := w095889 P Q f
  have t2 : w514042 (Q.map fa) (P.map fa) ≤ w514042 Q P := w095889 Q P fa
  have w823203 : w514042 (Q.map w249014) (P.map w249014) ≤ w514042 Q P := w095889 Q P w249014
  have w748634 := w030967 (Q.map fa) (P.map fa) (Q.map w249014) (P.map w249014)
  have w874698 := w460993 (P.map f) (Q.map f) ((P.map fa).prod (P.map w249014))
  rw [w033666] at t1 w874698
  rw [w215416 Q P] at t2 w823203
  linarith

end w357961.w560388.w646996
