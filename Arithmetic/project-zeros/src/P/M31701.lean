module

public import P.M62443

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace w633356

theorem w228227 {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, w143865⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast w143865)] at hn
  nlinarith [h n]

theorem w237398 {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def w161023 {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w033886 (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    v804236 (fun _ a => a) T n τ z =
      open Classical in if ∀ v, w161023 (z v) (τ v) then w857491 n T z else 0 := by
  unfold v804236 w161023; congr

theorem w161023.v017624 {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : w161023 a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (w237398 w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w509279 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : v804236 (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, w161023 (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [w033886] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem w428955 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : v804236 (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = w287727 wt τ :=
  sum_congr rfl fun v _ => ((w509279 h).1 v).v017624 (wt v)

def v036057 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then w857491 n T z else 0

open Classical in
private theorem w970623 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = w488702 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [w713528, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem w261423 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : v949032 S T :=
  ⟨_, w970623 h1 h0⟩

end w633356
open w633356

namespace w315049
variable (φ : w315049 V)

theorem w784391 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
      φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * b) :
    φ.w167355 T wt ≤ b := by
  refine w228227 (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.v305056 (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem w230113 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.w167355 S (fun v a => wt v (g v a)) ≤ φ.w167355 T wt := by
  classical
  refine φ.w017735 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert w970623 h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem w416846 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = w857491 n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.w167355 T wt := by
  have h2 := φ.w230113 hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.w857242 hR (wt := 0) (w895879 := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.w373042 hT, ← φ.w345339 hR] at *
  linarith

theorem w918041 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : v036057 T wt n c ≠ 0) : φ.val (v036057 T wt n c) + ∑ v, c v ≤ n * φ.w167355 T wt := by
  classical
  refine φ.w416846 hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [v036057, hz]) (fun z hz => by_contra fun hc => hz (by simp [v036057, hc]))
    fun z hz => ?_
  unfold v036057 at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end w315049
end w357961.v174784
