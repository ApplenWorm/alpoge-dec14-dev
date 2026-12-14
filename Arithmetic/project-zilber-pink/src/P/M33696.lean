module

public import P.M62385
import P.M61121

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w803861
open v887503 w529494 w919496
variable {L : Type*} [Lattice L] [w529494 L] (F G H : v887503 L)

def v382616 (β γ : ℝ) : v887503 L := (F.shift β).v467638 (G.shift γ)
def term (τ s : ℝ) : v887503 L := v382616 F G (τ * s) (-(1 - τ) * s)
def w321324 (τ a δ : ℝ) : ℕ → v887503 L
  | 0 => term F G τ a
  | k + 1 => (w321324 τ a δ k).v479243 (term F G τ (a + (k + 1) * δ))
def v036057 (s : ℝ) : ℝ := ((F.shift s).v467638 G).w907786
def w250974 (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).v467638 G) ^ 2 - 2 * (1 - τ) * (s * v036057 F G s - ∫ r in (0:ℝ)..s, v036057 F G r)

theorem w168543 (β γ : ℝ) :
    (v382616 F G β γ).pt = w529494.shift β F.pt ⊓ w529494.shift γ G.pt := rfl

theorem w066060 (β γ : ℝ) : v382616 F G β γ = ((F.shift (β - γ)).v467638 G).shift γ := by
  ext1
  rw [w168543, w488223, w486578, w488223, OrderIso.map_inf, ← w529494.shift_add, add_sub_cancel]

theorem w333062 (β γ : ℝ) : dist H (v382616 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).v467638 G) ^ 2 +
    2 * γ * (v036057 F G (β - γ) - H.w907786) + γ ^ 2 * rank L := by
  rw [w066060, dist_comm, v887503.w267539, dist_comm]
  rfl

theorem w355568 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).v467638 G) ^ 2 -
    2 * (1 - τ) * s * (v036057 F G s - H.w907786) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, w333062, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem w705388 (s : ℝ) : v036057 F G s = G.w907786 - w282760 G F s := by
  unfold v036057 v887503.w907786 v887503.w282760 w919496.rel
  rw [w486578, w488223, inf_comm]
  ring

theorem w769253 (r : ℝ) : (F.shift (-r)).v467638 G = ((G.shift r).v467638 F).shift (-r) := by
  ext1
  simp only [w486578, w488223, OrderIso.map_inf, w529494.w581254, inf_comm]

theorem w537626 (r : ℝ) : v036057 F G (-r) = v036057 G F r - r * rank L := by
  unfold v036057
  rw [w769253, v887503.w645241]
  ring

theorem w371220 : Monotone (v036057 F G) := fun _ _ h =>
  w919496.w472769 (inf_le_inf_right _ (v887503.w728060 F h))

theorem w595743 : Continuous (v036057 F G) :=
  v887503.w383946.comp (v887503.w278460 F G)

private theorem w069158 : Continuous fun s => dist H ((F.shift s).v467638 G) :=
  continuous_const.dist (v887503.w278460 F G)

theorem w285813 (τ : ℝ) : Continuous (w250974 F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((w595743 F G).intervalIntegrable (μ := volume)) 0
  have := w069158 F G H
  have := w595743 F G
  unfold w250974
  fun_prop

theorem w109206 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [w355568]
  have := w069158 F G H
  have := w595743 F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem w227962 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (w321324 F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, w321324]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [w321324]

theorem w116225 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (w321324 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [w321324] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem w138961 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (w321324 F G τ a δ k).v467638 (term F G τ (a + (k + 1) * δ)) =
      v382616 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (w116225 F G fun j hj =>
    inf_le_left.trans (v887503.w728060 F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (v887503.w728060 G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (w227962 F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (v887503.w728060 F (by nlinarith [mul_nonneg h0 hδ]))

theorem w405602 (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (v382616 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      w250974 F G H τ s - w250974 F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := w595743 F G
  have hint : (s - (s - τ * δ)) * v036057 F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, v036057 F G r) - ∫ r in (0:ℝ)..(s - τ * δ), v036057 F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => v036057 F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => w371220 F G hr.1)
  rw [w333062, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, w355568]
  unfold w250974
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem w913447 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (w321324 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (w250974 F G H τ (a + (j + 1) * δ) - w250974 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [w321324]
  | succ k ih =>
    have h := v887503.w453993 H (w321324 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := w405602 F G H hτ (a + (k + 1) * δ) hδ
    rw [w138961 F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, w321324]
    linarith

theorem w321702 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, w168543]
  refine (w449074 _ _ _).trans ((add_le_add
    ((w473026 inf_le_left _).trans (v887503.w049956 F _ _))
    ((w473026 inf_le_right _).trans (v887503.w049956 G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem w684574 (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (w250974 F G H τ c - w250974 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).v467638 F) ^ 2 + τ * dist H ((F.shift c).v467638 G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, w282760 F G r) - c * w282760 F G c) +
        ((∫ r in (0:ℝ)..c, w282760 G F r) - c * w282760 G F c))) := by
  have e : ∀ (X Y : v887503 L) r, w282760 Y X r = Y.w907786 - v036057 X Y r := fun X Y r => by
    rw [w705388]; ring
  have w680519 : ∀ X Y : v887503 L,
      ∫ r in (0:ℝ)..c, w282760 Y X r = c * Y.w907786 - ∫ r in (0:ℝ)..c, v036057 X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((w595743 X Y).intervalIntegrable _ _)]
    simp
  have w997307 : ∫ r in (0:ℝ)..(-c), v036057 F G r =
      -(∫ r in (0:ℝ)..c, v036057 G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => v036057 F G r)
    simp only [w537626, neg_zero] at h
    rw [intervalIntegral.integral_sub ((w595743 G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).v467638 G) ^ 2 =
      dist H ((G.shift c).v467638 F) ^ 2 - 2 * c * (v036057 G F c - H.w907786) + c ^ 2 * rank L := by
    rw [w769253, dist_comm, v887503.w267539, dist_comm]
    unfold v036057
    ring
  unfold w250974
  rw [w355568, hX, w537626, w997307, w680519 F G, w680519 G F, e G F c, e F G c]
  ring

theorem w880375 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (w250974 F G H τ c - w250974 F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [w684574]
  have d (X Y : v887503 L) := ((tendsto_const_nhds (x := H)).dist (v887503.w128851 X Y)).pow 2
  have i (X Y : v887503 L) := w345411 (v887503.w581343 X Y)
    (v887503.w916921 X Y) (v887503.w119537 X Y)
  rw [v887503.w375710 F G, integral_add (v887503.w119537 F G) (v887503.w119537 G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end w357961.w803861
