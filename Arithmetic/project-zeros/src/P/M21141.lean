module
public import P.M15191

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w874080

variable {k : Type} [Field k] {ι : Type}

open Classical in
def w058367 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if w465446 l f g = 0 then 0 else a - w698702 b (w555703 f g) (w465446 l f g)

def w906400 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, w058367 (a v) (b v) (l v) f g + w555703 f g

theorem w544770 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : w161648 a b l f g = a - 2 * w058367 a b l f g := by
  unfold w161648 w058367
  split_ifs <;> omega

theorem w402683 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    w057002 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * w906400 a N b l f g := by
  simp only [w057002, w906400, w544770, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem w768249 (l : OnePoint k) (f g : k[X]) : (w465446 l f g).natDegree ≤ w555703 f g :=
  w207735 (D := w555703 f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem w390888 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ w380327 a N b l (w906400 a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => w058367 (a v) (b v) (l v) f g
  have hc := w847601 m N b
  refine ⟨w008604 m N b, w993789 m N b, ⟨?_, ?_, fun v w573381 => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [w839803]
  by_cases h0 : w465446 (l v) f g = 0
  · rw [h0, mul_zero]; exact w921236 _ _ _
  have hq := w768249 (l v) f g
  refine ((w931901 m b w573381).mul hc hq ((w454966 hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, w058367, h0, ↓reduceIte]; omega

theorem w374134 (hb : Set.InjOn b N) (h : w380327 a N b l D x y) (w713276 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ w906400 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := w390888 a N b l f g
  refine hs.v812981 hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 w713276)

theorem w141525 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem w878829 {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    w555703 (c * f) (c * g) = c.natDegree + w555703 f g := by
  have w783849 : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold w555703
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => w783849 ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem w389250 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : w380327 a N b l D (c * f) (c * g)) : w906400 a N b l f g ≤ D := by
  have hl : w555703 (c * f) (c * g) ≤ D := max_le h.w287158 h.w738747
  rw [w878829 hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + w555703 f g := ⟨D - w555703 f g, by omega⟩
  have w613851 : c.natDegree ≤ E := by omega
  have w573381 : ∀ v ∈ N, w929671 (b v) E (w058367 (a v) (b v) (l v) f g) c := by
    intro v w573381
    by_cases h0 : w465446 (l v) f g = 0
    · simp only [w058367, h0, ↓reduceIte]; exact w606123 _ _ _
    have hq := w768249 (l v) f g
    have h1 := h.w684590 v w573381
    rw [w839803, w244066 (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add w613851 hq)),
      w241310 _ w613851 hq hc h0] at h1
    rw [w244066 hc w613851]; simp only [w058367, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := w803581 (fun v => w058367 (a v) (b v) (l v) f g) b N hb hc w613851 w573381
  simp only [w906400]; omega

theorem w980983 (hb : Set.InjOn b N) (h : w380327 a N b l D x y) (h' : w380327 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    w906400 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := w141525 hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have w713276 : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := w374134 hb h' w713276
  have := w389250 hb hfg hc h
  omega

theorem v074849 (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem v335169 {u : k} (hu : u ≠ 0) (s t : k) : v455516 (u * s) (u * t) = v455516 s t := by
  unfold v455516
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem w259105 {u : k} (hu : u ≠ 0) (f g : k[X]) : w689577 (C u * f) (C u * g) = w689577 f g := by
  funext s
  simp only [w689577, w555703, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, v335169 hu]

theorem w704179 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |w161648 a b l f g - w161648 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold w161648
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end w357961.w080701.w874080
