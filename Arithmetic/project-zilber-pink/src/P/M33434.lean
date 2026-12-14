module

public import P.M65033
import P.M11882
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803.w875043
open w903466 w560912 v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def w463649 (S : v232698 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.v804745 (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem w924188 (h : S.v208099 y x.1) : w463649 S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', w833458⟩ := Set.mem_iUnion.1 hx'
  have hlim := (v232698.v208099.w844922 h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, w833458, w352097.w582702 S] with i hi hl h1
  refine ⟨y' i, hl.w694196.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem w841282 (h : S.w668408 y) (ht : w463649 S y) : ∃ x : S.X, S.v208099 y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := v232698.w668408.v153612 h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, w573381, hd⟩
    have e : w903466.w225675 (y i) ≤ dist (y i) v + w903466.w225675 v := dist_triangle _ _ _
    have := w573381.w847700 (by positivity) (w352097.w136977 S.A).le
    nlinarith⟩
  refine ⟨(⟨x, v232698.v208099.w050328 hx fun ε hε => ?_⟩ : S.w733139), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, w573381, hd⟩
  have := w851739 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact w573381) (y i)
  linarith

theorem w808733 (h : S.v208099 y x.1) (h' : S.v208099 y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem w535346 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).w219048 (t • (y' i).w219048) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.w844922 hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    w352097.w815415 S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).w219048 + t * dist (y' i) (y' i).w219048 + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.w795797.2.2.add (h'.w795797.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).w219048 (t • (y' i).w219048) - dist (y i) (z i)| ≤
      dist (y i) (y i).w219048 + t * dist (y' i) (y' i).w219048 + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).w219048 (t • (y' i).w219048) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).w219048) (t • y' i) (z i)
    rw [w903466.w889043, dist_comm (y' i).w219048] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).w219048 (y i), dist_comm (y' i).w219048 (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).w219048 (t • (y' i).w219048) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem w923838 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (w352097.w503979 S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem w104495 (h : S.w668408 y) (fin : ∀ i, S.A.w152852 (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.w285291 (fin i)), Real.norm_of_nonneg (S.d.w285291 (h.fin i))]
  exact le i

private theorem w185734 (y : ℕ → S.A.M.F) :
    (fun i => (w783368 (a i) (k i) (y i)).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine w352097.w118561 S (w352097.w815415 S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact w786437 _ _ _ (w352097.w136977 S.A)

theorem w749067 (h : S.w668408 y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w790841 : S.X, S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1 := by
  have hm := w352097.w136977 S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => w669865 (S := S) (a i) (k i) (h.fin i)
  refine w841282 ⟨fin, ⟨fun i => 2 * k i + 1, fun i => w779579 _ _ hm (hρ i),
    w923838 hk⟩, w185734 y, w104495 h fin fun i => ?_⟩ fun ε hε => ?_
  · have := w631218 (S := S) (a i) (k i) (hρ i)
    have := S.d.w285291 (w962658 (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨w783368 (a i) (k i) (y i),
      (w252313 (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem w920238 (h : S.v208099 y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w804753 : S.X, S.v208099 (fun i => w766314 (a i) (k i) (y i)) w804753.1 := by
  have hm := w352097.w136977 S.A
  obtain ⟨ρ, hρ, w873977⟩ := h.1.range
  have fin := fun i => w962658 (S := S) (a i) (k i) (h.1.fin i)
  refine w841282 ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => w746606 _ _ hm (hρ i),
    (w873977.add (w923838 hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (w185734 (a := a) (k := k) y)).congr_left fun i => ?_,
    w104495 h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := w115079 (w766314 (a i) (k i) (y i)) (w783368 (a i) (k i) (y i))
    rw [w061887] at this
    linarith
  · have := w631218 (S := S) (a i) (k i) (hρ i)
    have := S.d.w285291 (w669865 (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := w924188 h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, w573381, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, w721472⟩ := w275943 (a i) (k i) (y i) hm w573381
    refine ⟨w, hw.mono ?_, w721472.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem w266353 (h : S.v208099 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w790841 : S.X, S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1 ∧
      ∀ z, S.v319415.Top (P₀ R) z → S.w469344 x z = S.D x →
      S.ht (fun i => w783368 (a i) (k i) (y i)) ≤ S.w469344 w790841 z := by
  obtain ⟨w790841, hm⟩ := w749067 (a := a) h.1 hk
  obtain ⟨w804753, hr⟩ := w920238 (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), w496816 (w766314 (a i) (k i) (y i)) (w783368 (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => w799703 _ _ _
  have w046396 : (fun i => w766314 (a i) (k i) (y i) ⊞₂ w783368 (a i) (k i) (y i)) = y :=
    funext fun i => w061887 _ _ _
  have hx : w593988.box w804753 w790841 = x := by
    have hs := (hr.box hm).1
    rw [w046396] at hs
    exact w808733 hs h
  refine ⟨w790841, hm, fun z hz hb => ?_⟩
  have w774704 := hr.w307603 hm hc
  rw [w046396] at w774704
  have w040218 := hr.w162561 hm hc z
  rw [hx] at w040218
  have h₁ : S.w469344 w804753 z ≤ S.D w804753 := hz w804753
  have h₂ := S.w579976 hr
  linarith

end w357961.w075803.w875043
