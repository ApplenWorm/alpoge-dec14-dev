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
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [w410939, w707443.w381272, hγ, hβ]
    · simp [w410939, w707443.w381272, hγ]
  · simp [w410939, w707443.w381272]

theorem w761848 {P : (w536022 n → w453644) → Prop} {y : w300491 v998482} {Z : w536022 n → w453644} (base : P Z)
    (step : ∀ V β, P V → P (w707443.w381272 (β, false) (β, true) (y β.v153197) V)) : P (v099498 y Z) := by
  rw [← w561079]
  induction (Finset.univ : Finset (w036615 n)) using Finset.induction_on with
  | empty => rwa [w819448]
  | insert β s hβ ih => exact w976782 hβ y Z ▸ step _ β ih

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

theorem w855414 {A : Type} [CommRing A] (y : w300491 A) : Function.Surjective (w615164 (n := n) y) := fun v =>
  ⟨v099498 (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [w615164, v099498]⟩

end Frames

section Weights
variable {n : ℕ}

theorem w607245 {β : w036615 n} : β.v153197 = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [w036615.v153197]
  · simpa [w036615.v153197] using (Fin.castSucc_lt_last l).ne

theorem w838611 (hn : 0 < n) (β : w036615 n) : β.v879376 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def v121985 (hn : 0 < n) (β : w036615 n) : Fin n := ⟨β.v879376, w838611 hn β⟩

def v918387 (s t : w036615 n → ℝ≥0) (α : w536022 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem w383210 (hn : 0 < n) (s t : w036615 n → ℝ≥0) : wt s t = w308083 (fun α => v121985 hn α.1) (v918387 s t) := by
  funext q
  simp [wt, w308083, w939442, v121985, v918387, Fin.ext_iff]

theorem w803443 (hn : 0 < n) (s t : w036615 n → ℝ≥0) (β : w036615 n) (j : Fin n) :
    wt s t ((β, false), j) = w939442 (v121985 hn β) (s β) j := by
  simp [w383210 hn, w308083, v918387]

theorem w026550 (hn : 0 < n) (s t : w036615 n → ℝ≥0) (β : w036615 n) (j : Fin n) :
    wt s t ((β, true), j) = w939442 (v121985 hn β) (t β) j := by
  simp [w383210 hn, w308083, v918387]

theorem w406458 (s s' t t' : w036615 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem w006112 (ξ : ℝ≥0) (s t : w036615 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem w005382 (hn : 0 < n) {s t : w036615 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [w803443 hn, w939442] using congrFun h ((β, false), v121985 hn β)
  · simpa [w026550 hn, w939442] using congrFun h ((β, true), v121985 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem w049881 (hn : 0 < n) {s : w036615 n → ℝ≥0} (hs : ∀ β, s β = if w036615.v153197 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then w939442 (v121985 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [w803443 hn, hs, w607245, hβ, w939442]
  · simp [wt]

end Weights

theorem w450643 {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] {Z : σ → w453644} (h : w678855.w889322 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.w152492 h a a
  rw [e, w593988.w935995, eq_comm] at sum
  have κ := W.w664480
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : w913560}

theorem w768427 : Tendsto (fun i => R.w195082 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp w508728

theorem w184393 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w508728.eventually_gt_atTop 0] with i w513829
  rw [mul_div_cancel_right₀ _ w513829.ne']

theorem w387061 : R.w300071 R.w195082 ∧ R.v115716 R.w195082 = 0 :=
  w341503 (Eventually.of_forall fun _ => le_rfl) two_pos w768427

theorem w557871 {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.w300071 (fun i => t * R.J i) ∧ R.v115716 (fun i => t * R.J i) = t := by
  refine w341503 ?_ h2 (w184393 t)
  filter_upwards [w768427.eventually_le_const h0, w508728.eventually_gt_atTop 0] with i hi w513829
  rwa [div_le_iff₀ w513829] at hi

theorem w094882 {u : v998482} (h : R.v860484 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (v860484.w457222 ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem w627428 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop w508728

theorem w104817 {u : v998482} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.w195082 i) ≤ Real.exp (t * R.J i) := by
  have lim := (w150153.w172128.add h).add w768427
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, w508728.eventually_gt_atTop 0] with i hi w513829
  rw [← add_div, ← add_div, div_le_iff₀ w513829] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log w513829, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem w815426 {X : w453644} (h : R.v322820 X R.w195082) (c : ℤ) : R.v721114 ((c : v998482) • X) := fun ε hε => by
  refine w707443.w937337 h.v746011 _ ?_
  filter_upwards [w104817 (u := c) (w627428 c) hε, w508728.eventually_ge_atTop 1] with i hi w513829
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) w513829

theorem w181798 {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (h : R.v490046 Z z) {α γ : σ} (w713276 : γ ≠ α)
    (u : v998482) : R.w045432 fun i => w514042 (w682678.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((w682678.map (Z α i)).prod (w682678.map ((u • Z γ) i))) :=
  w262676.w291607 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.w393140 α (fun _ : Unit => γ) fun _ => w713276).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end w357961.w560388.w646996
