module

public import P.M76933

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def w118812 (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, w476846 H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' θ acc acc' J J' : ℝ}

theorem w118812.mono (h : w118812 θ acc J H S T) (ha : acc ≤ acc') (w513829 : J ≤ J') (hH : H ≤ H') :
    w118812 θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  exact ⟨ι, _, R, c, Z, hc.trans w513829, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (h x).trans ha⟩

theorem w118812.right (h : w118812 θ acc J H S T) (h' : w476846 H' T U) : w118812 θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  refine ⟨ι, _, R, c, Z, hc, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans ?_⟩, h⟩
  exact le_mul_of_one_le_right (zero_le_one.trans (hR i).1.v207317) h'.v207317

theorem w476846.w414408 (h : w476846 H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) : w118812 θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem w118812.v011456 {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ} {W : (∀ v, X v) → ℤ}
    (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc) (h' : ∀ k, w118812 (c k) acc' J H (S' k) T) :
    w118812 θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι inst R d Z hc hR h' using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2, fun x => W x + ∑ k, Z k x, ?_,
    fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_card_nsmul univ _ J fun k _ => hc k
  · have e : θ * S x - ∑ p : Σ k, ι k, d p.1 p.2 * R p.1 p.2 x - ((W x + ∑ k, Z k x : ℤ) : ℝ) =
        (θ * S x - ∑ k, c k * S' k x - W x) + ∑ k, (c k * S' k x - ∑ i, d k i * R k i x - Z k x) := by
      rw [Fintype.sum_sigma, sum_sub_distrib, sum_sub_distrib]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans ?_))
    simpa using sum_le_card_nsmul univ _ acc' fun k _ => h' k x

@[simp, norm_cast] theorem w353566 (s : SignType) : ((s : ℚ) : ℝ) = s := by cases s <;> simp

theorem w888257 (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
  cases s v <;> simp

theorem w615740 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (w780338 A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [w780338, w488702]

theorem w946237 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : w356815 (w780338 A T) T :=
  ⟨fun v x y => A v x y, fun x => by simp [w780338]⟩

theorem w855403 (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (w888257 _)

theorem w224905 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(w780338 A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [w615740]
  exact w855403 A (fun y => T y) x

theorem w186463.w414408 {J : ℕ} (h : w186463 θ acc J S T) (hH : 1 ≤ H) (hT : ∑ y, |(T y : ℝ)| ≤ H) :
    w118812 θ acc J H S T := by
  obtain ⟨A, e, Z, h⟩ := h
  refine ⟨Fin J, inferInstance, fun j => w780338 (A j) T, fun j => (2 ^ e j)⁻¹, Z, by simp,
    fun j => ⟨(w946237 _ _).w273642 hH, fun x => ?_⟩, fun x => ?_⟩
  · exact (w224905 _ T x).trans hT
  · simpa only [div_eq_inv_mul] using h x

theorem w118812.w780338 {N : ℝ} (h : w118812 θ acc J H T U) (A : ∀ v, X v → Y v → SignType) (hN : 1 ≤ N)
    (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    w118812 θ (N * acc) J (N * H) (w780338 A T) U := by
  obtain ⟨ι, _, R, c, W, w513829, hR, h⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ) (x : ∀ v, X v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b x hb hf =>
    (w855403 A f x).trans <| (sum_le_card_nsmul univ _ b fun y _ => hf y).trans <| by
      simpa using mul_le_mul_of_nonneg_right hc hb
  refine ⟨ι, _, fun i => w357961.w780338 A (R i), c, fun x => ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℤ)) * W y, w513829,
    fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · exact ((w946237 A _).w214213 (hR i).1).mono
      (le_mul_of_one_le_left (zero_le_one.trans (hR i).1.v207317) hN)
  · rw [w615740]
    exact key _ _ x (zero_le_one.trans (hR i).1.v207317) (hR i).2
  · convert key _ _ x ha h using 2
    simp only [w615740, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    push_cast
    simp only [mul_left_comm]

theorem w118812.v121055 {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ} (h : w118812 θ acc J H S' T)
    (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : w118812 θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, w513829, hR, h⟩ := h
  have key : ∀ (t b : ℝ) (x : ∀ v, X v), |t| ≤ b → |(∏ v, (a v (x v) : ℝ)) * t| ≤ b := fun t b x ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w888257 _)).trans ht
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), w513829, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · exact (w356815.v121055 (fun v x => a v x) g fun x => by simp).w214213 (hR i).1
  · simpa using key _ _ x ((hR i).2 _)
  · convert key _ _ x (h fun v => g v (x v)) using 2
    simp only [hS, mul_sub, mul_sum]
    push_cast
    simp only [mul_left_comm]

end w357961
