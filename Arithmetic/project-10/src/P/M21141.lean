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
  split_ifs
  · simp
  · omega

theorem w402683 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    w057002 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * w906400 a N b l f g := by
  simp only [w057002, w906400, w544770, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem w768249 (l : OnePoint k) (f g : k[X]) : (w465446 l f g).natDegree ≤ w555703 f g :=
  w207735 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem w390888 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ w380327 a N b l (w906400 a N b l f g) (c * f) (c * g) := by
  classical
  have h : w380327 (fun v => a v - w058367 (a v) (b v) (l v) f g) N b l (w555703 f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (w454966 (w768249 _ f g)).2 ?_⟩
    unfold w058367
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, w993789 _ N b, h.mul (w847601 _ N b) (fun v w573381 => w931901 _ b w573381)
    fun v _ => by omega⟩

theorem w374134 (hb : Set.InjOn b N) (h : w380327 a N b l D x y) (w713276 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ w906400 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := w390888 a N b l f g
  refine hs.v812981 hb h fun e => mul_ne_zero hc (sub_ne_zero.2 w713276) ?_
  rw [← e]
  ring

theorem w141525 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem w878829 {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    w555703 (c * f) (c * g) = c.natDegree + w555703 f g := by
  unfold w555703
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem w389250 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : w380327 a N b l D (c * f) (c * g)) : w906400 a N b l f g ≤ D := by
  have hD : c.natDegree + w555703 f g ≤ D := w878829 hc hfg ▸ max_le h.w287158 h.w738747
  obtain ⟨E, rfl⟩ : ∃ E, D = E + w555703 f g := ⟨D - w555703 f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have w573381 : ∀ v ∈ N, w929671 (b v) E (w058367 (a v) (b v) (l v) f g) c := fun v w573381 => by
    unfold w058367
    split_ifs with h0
    · exact w606123 _ _ _
    · have h1 := (w244066 (w839803 (l v) c f g ▸ mul_ne_zero hc h0) (h.v231836 v)).1 (h.w684590 v w573381)
      rw [w839803, w241310 _ hE (w768249 _ f g) hc h0] at h1
      exact (w244066 hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := w803581 _ b N hb hc hE w573381
  unfold w906400
  omega

theorem w980983 (hb : Set.InjOn b N) (h : w380327 a N b l D x y) (h' : w380327 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    w906400 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := w141525 hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have w713276 : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := w374134 hb h' w713276
  have h2 := w389250 hb hfg hc h
  omega

theorem v074849 (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem v335169 {u : k} (hu : u ≠ 0) (s t : k) : v455516 (u * s) (u * t) = v455516 s t := by
  unfold v455516
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem w259105 {u : k} (hu : u ≠ 0) (f g : k[X]) : w689577 (C u * f) (C u * g) = w689577 f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [w689577, w555703, natDegree_C_mul hu, v335169 hu]
  | coe v => simp [w689577, v335169 hu]

theorem w704179 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |w161648 a b l f g - w161648 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold w161648
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end w357961.w080701.w874080
