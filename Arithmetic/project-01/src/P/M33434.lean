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

theorem w924188 (h : S.v208099 y x.1) : w463649 S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.w410940.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.w582702] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.w831028 y i).v311397 c, mul_comm (c : ℝ) _ ▸ (w750666 _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [w903466.v039638, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem w841282 (h : S.w668408 y) (ht : w463649 S y) : ∃ x : S.X, S.v208099 y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.v208099 y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine w668408.v153612 h ⟨1 + c, hc.mono fun i ⟨v, w573381, w305471⟩ => ?_⟩
    have short := w573381.w847700 (by positivity) (w352097.w136977 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add w305471 short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.w050328 fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, w573381, w305471⟩ => (w851739 w573381 _).trans (by linarith)⟩

theorem w808733 (h : S.v208099 y x.1) (h' : S.v208099 y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem w535346 (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).w219048 (t • (y' i).w219048) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, w305471, -⟩ := h'.smul t
  have err := (h.w795797.2.2.add (h'.w795797.2.2.const_mul (t : ℝ))).add
    (w352097.w815415 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.w844922 rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).w219048), w305471 i, w903466.v039638 t (y' i) (y' i).w219048]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem w923838 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (w352097.w503979 S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem w104495 (h : S.w668408 y) (fin : ∀ i, S.A.w152852 (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.w285291 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem w185734 (y : ℕ → S.A.M.F) :
    (fun i => (w783368 (a i) (k i) (y i)).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  w352097.w118561 S (w352097.w815415 S (.of_forall fun _ => w786437 _ _ _ (w352097.w136977 S.A)))

theorem w749067 (h : S.w668408 y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w790841 : S.X, S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1 := by
  obtain ⟨ρ, w501155, -⟩ := h.range
  have fin := fun i => w669865 (a i) (k i) (h.fin i)
  refine w841282 ⟨fin, ⟨_, fun i => w779579 _ _ (w352097.w136977 S.A) (w501155 i), w923838 hk⟩,
    w185734 y, w104495 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (w252313 _ (k i) _ (w352097.w136977 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [w631218 (a i) (k i) (w501155 i), S.d.w285291 (w962658 (a i) (k i) (h.fin i))]

theorem w920238 (h : S.v208099 y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w804753 : S.X, S.v208099 (fun i => w766314 (a i) (k i) (y i)) w804753.1 := by
  obtain ⟨ρ, w501155, hρ⟩ := h.1.range
  have fin := fun i => w962658 (a i) (k i) (h.1.fin i)
  refine w841282 ⟨fin, ⟨_, fun i => w746606 _ _ (w352097.w136977 S.A) (w501155 i), ?_⟩, ?_,
    w104495 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (w923838 hk)
  · refine (h.1.mean.sub (w185734 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← w115079, w061887]
  · linarith [w631218 (a i) (k i) (w501155 i), S.d.w285291 (w669865 (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := w924188 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, w573381, w305471⟩ hi
    obtain ⟨w, hw, w040689⟩ := w275943 (a i) (k i) (y i) (w352097.w136977 S.A) w573381
    exact ⟨w, hw.mono (by push_cast; linarith), w040689.trans w305471⟩

theorem w266353 (h : S.v208099 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ w790841 : S.X, S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1 ∧ ∀ z, S.v319415.Top (P₀ R) z → S.w469344 x z = S.D x →
      S.ht (fun i => w783368 (a i) (k i) (y i)) ≤ S.w469344 w790841 z := by
  obtain ⟨w790841, hm⟩ := w749067 (a := a) h.1 hk
  obtain ⟨w804753, hr⟩ := w920238 (a := a) h hk
  refine ⟨w790841, hm, fun z top w983705 => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), w496816 (w766314 (a i) (k i) (y i)) (w783368 (a i) (k i) (y i)) :=
    .of_forall fun i => w799703 _ _ _
  have w580392 := hr.w307603 hm chain
  have sum := (hr.box hm).1
  simp only [w061887] at w580392 sum
  obtain rfl : x = w804753 ⊞ w790841 := w808733 h sum
  have w433116 : S.w469344 w804753 z ≤ S.D w804753 := top w804753
  linarith [hr.w162561 hm chain z, S.w579976 hr, show S.ht (fun i => y i) = S.ht y from rfl]

end w357961.w075803.w875043
