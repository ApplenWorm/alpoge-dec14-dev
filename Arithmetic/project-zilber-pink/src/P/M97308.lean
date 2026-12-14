module

public import P.M76933

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def w118812 (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, w476846 H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
  {H H' θ acc acc' J J' : ℝ}

theorem w118812.mono (h : w118812 θ acc J H S T) (ha : acc ≤ acc') (w513829 : J ≤ J') (hH : H ≤ H') :
    w118812 θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι.trans w513829, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (hx x).trans ha⟩

theorem w118812.right (h : w118812 θ acc J H S T) (h' : w476846 H' T U) :
    w118812 θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.v207317) h'.v207317)⟩, hx⟩

theorem w476846.w414408 (h : w476846 H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) :
    w118812 θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem w118812.v011456 {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, w118812 (c k) acc' J H (S' k) T) :
    w118812 θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hι hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2,
    fun x => W x + ∑ k, Z k x, ?_, fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum fun k (_ : k ∈ univ) => hι k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) => hx k x))) using 2
    · simp only [Fintype.sum_sigma, sum_sub_distrib]
      push_cast
      ring
    · simp

@[simp, norm_cast] theorem w353566 (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem w888257 (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by rcases s v with _ | _ | _ <;> simp

theorem w615740 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (w780338 A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [w780338, w488702]

theorem w946237 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    w356815 (w780338 A T) T :=
  ⟨fun v a b => A v a b, fun x => by simp only [w780338, SignType.intCast_cast]⟩

theorem w855403 (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (w888257 _)

theorem w224905 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(w780338 A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [w615740]
  exact w855403 A _ x

theorem w186463.w414408 {J : ℕ} (h : w186463 θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : w118812 θ acc J H S T := by
  obtain ⟨A, e, W, hx⟩ := h
  exact ⟨Fin J, inferInstance, fun j => w780338 (A j) T, fun j => (2 ^ e j)⁻¹, W, by simp,
    fun j => ⟨(w946237 _ _).w273642 hH, fun x => (w224905 _ _ x).trans hT⟩,
    fun x => by simpa only [div_eq_inv_mul] using hx x⟩

theorem w118812.w780338 {N : ℝ} (h : w118812 θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    w118812 θ (N * acc) J (N * H) (w780338 A T) U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ), 0 ≤ b → (∀ y, |f y| ≤ b) → ∀ x : ∀ v, X v,
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b hb hf x =>
    (w855403 A f x).trans <| (sum_le_sum fun y _ => hf y).trans <| by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.v207317
  refine ⟨ι, _, fun i => w357961.w780338 A (R i), c,
    fun x => ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hι, fun i => ⟨((w946237 A _).w214213
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x => ?_⟩, fun x => ?_⟩
  · rw [w615740]
    exact key _ _ (hH i) (hR i).2 x
  · convert key _ _ ha hx x using 2
    simp only [w615740, mul_sum]
    rw [sum_comm]
    push_cast [SignType.intCast_cast]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

theorem w118812.v121055 {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ}
    (h : w118812 θ acc J H S' T) (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : w118812 θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have hp (x : ∀ v, X v) : |∏ v, (a v (x v) : ℝ)| ≤ 1 := w888257 _
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), hι, fun i => ⟨(w356815.v121055
      (fun v y => a v y) g fun x => by simp [SignType.intCast_cast]).w214213 (hR i).1,
      fun x => ?_⟩, fun x => ?_⟩
  · push_cast [w353566]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans ((hR i).2 _)
  · convert mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans (hx fun v => g v (x v)) using 1
    rw [hS, ← abs_mul]
    push_cast [SignType.intCast_cast, w353566]
    simp only [mul_sub, mul_sum]
    ring_nf

end w357961
