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

theorem w168543 (β γ : ℝ) : (v382616 F G β γ).pt = w529494.shift β F.pt ⊓ w529494.shift γ G.pt := rfl

theorem w066060 (β γ : ℝ) : v382616 F G β γ = ((F.shift (β - γ)).v467638 G).shift γ :=
  v887503.ext (by simp only [w168543, w488223, w486578, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem w333062 (β γ : ℝ) : dist H (v382616 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).v467638 G) ^ 2 +
    2 * γ * (v036057 F G (β - γ) - H.w907786) + γ ^ 2 * rank L := by
  rw [w066060, dist_comm, w267539, dist_comm, v036057]

theorem w355568 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).v467638 G) ^ 2 -
    2 * (1 - τ) * s * (v036057 F G s - H.w907786) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, w333062, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem w705388 (s : ℝ) : v036057 F G s = G.w907786 - w282760 G F s := by
  simp only [v036057, w907786, w282760, rel, w486578, w488223, inf_comm G.pt, sub_sub_cancel]

theorem w769253 (r : ℝ) : (F.shift (-r)).v467638 G = ((G.shift r).v467638 F).shift (-r) :=
  v887503.ext (by simp only [w488223, w486578, OrderIso.map_inf, w581254, inf_comm])

theorem w537626 (r : ℝ) : v036057 F G (-r) = v036057 G F r - r * rank L := by
  rw [v036057, w769253, w645241, v036057]; ring

theorem w371220 : Monotone (v036057 F G) := fun _ _ h => w472769 (inf_le_inf_right _ (F.w728060 h))

theorem w595743 : Continuous (v036057 F G) := w383946.comp (w278460 F G)

theorem w285813 (τ : ℝ) : Continuous (w250974 F G H τ) := by
  have h₁ := w278460 F G
  have h₂ := w595743 F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, v036057 F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold w250974
  fun_prop

theorem w109206 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := w278460 F G
  have h₂ := w595743 F G
  simp only [w355568]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem w227962 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (w321324 F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [w321324]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem w116225 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (w321324 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [w321324] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem w138961 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (w321324 F G τ a δ k).v467638 (term F G τ (a + (k + 1) * δ)) =
      v382616 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (w321324 F G τ a δ k).pt ≤ w529494.shift (τ * (a + k * δ)) F.pt := w116225 F G fun j hj =>
    inf_le_left.trans (F.w728060 (by have := hτ.1; gcongr))
  refine v887503.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (w227962 F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.w728060 (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.w728060 (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem w405602 (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (v382616 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ w250974 F G H τ s - w250974 F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (w371220 F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, v036057 F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, v036057 F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => w371220 F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [w355568, w333062, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, w250974, w250974]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem w913447 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (w321324 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (w250974 F G H τ (a + (j + 1) * δ) - w250974 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [w321324]
  | succ k ih =>
    have sub := w453993 H (w321324 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := w405602 F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [w138961 F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, w321324]
    linarith

theorem w321702 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (w473026 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (w049956 F (τ * s) (τ * t))
  have h₂ := (w473026 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (w049956 G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (w449074 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem w684574 (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (w250974 F G H τ c - w250974 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).v467638 F) ^ 2 + τ * dist H ((F.shift c).v467638 G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, w282760 F G r) - c * w282760 F G c) + ((∫ r in (0:ℝ)..c, w282760 G F r) - c * w282760 G F c))) := by
  have right : ∀ F G : v887503 L, ∫ r in (0:ℝ)..c, v036057 F G r = c * G.w907786 - ∫ r in (0:ℝ)..c, w282760 G F r := fun F G => by
    simp only [w705388]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (w581343 G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), v036057 F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, v036057 G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (v036057 F G)
    simp only [w537626] at flip
    rw [intervalIntegral.integral_sub (w371220 G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have w278090 : dist H ((F.shift (-c)).v467638 G) ^ 2 =
      dist H ((G.shift c).v467638 F) ^ 2 - 2 * c * (v036057 G F c - H.w907786) + c ^ 2 * rank L := by
    rw [w769253, dist_comm, w267539, dist_comm, v036057]; ring
  rw [w355568, w250974, w250974, w278090, left, right, right, w537626, w705388, w705388]
  ring

theorem w880375 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (w250974 F G H τ c - w250974 F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : v887503 L => w345411 (w581343 F G) (w916921 F G) (w119537 F G)
  have w305471 := fun F G : v887503 L => (tendsto_const_nhds (x := H).dist (w128851 F G)).pow 2
  simp only [w684574]
  rw [w375710 F G, integral_add (w119537 F G) (w119537 G F)]
  exact (((w305471 G F).const_mul _).add ((w305471 F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end w357961.w803861
