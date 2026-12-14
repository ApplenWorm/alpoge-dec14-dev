module

public import P.M62443

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace w633356

theorem w228227 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h2.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n : ℕ => b + C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (b + C * 0)) :=
    tendsto_const_nhds.add (h1.const_mul C)
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_of_mul_le_mul_left ((h n).trans_eq ?_) hn'
  field_simp

theorem w237398 {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm]

def w161023 {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop := open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w033886 (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) (z : ∀ v, Fin n → X v) :
    v804236 (fun _ a => a) T n τ z = open Classical in if ∀ v, w161023 (z v) (τ v) then w857491 n T z else 0 := by
  unfold v804236 w161023
  congr

theorem w161023.v017624 {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : w161023 a τ) (w : A → ℝ) :
    ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  rw [w237398]
  exact sum_congr rfl fun l _ => by rw [← h l]

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w509279 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ} {z : ∀ v, Fin n → X v}
    (h : v804236 (fun _ a => a) T n τ z ≠ 0) : (∀ v, w161023 (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [w033886] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  exact ⟨h1, fun i => prod_ne_zero_iff.1 h2 i (mem_univ i)⟩

omit [DecidableEq V] in
theorem w428955 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ} {z : ∀ v, Fin n → X v}
    (h : v804236 (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) : ∑ v, ∑ i, wt v (z v i) = w287727 wt τ :=
  sum_congr rfl fun v _ => ((w509279 h).1 v).v017624 (wt v)

def v036057 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ) (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then w857491 n T z else 0

theorem w261423 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : v949032 S T := by
  classical
  refine v949032.v121055 (fun v a => if p v a then 1 else 0) g fun x => ?_
  rw [Fintype.prod_boole]
  split_ifs with h
  · rw [one_mul, h1 x h]
  · rw [zero_mul]
    exact not_not.1 fun hx => h (h0 x hx)

end w633356
open w633356

namespace w315049
variable (φ : w315049 V)

theorem w784391 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) {b : ℝ}
    (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 → φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * b) :
    φ.w167355 T wt ≤ b := by
  obtain ⟨τ, hτ, -⟩ := φ.v305056 (fun _ a => a) wt h0 1
  refine csSup_le ⟨_, 1, τ, one_pos, hτ, rfl⟩ ?_
  rintro _ ⟨n, σ, hn, hσ, rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm]
  exact h n σ hσ

theorem w230113 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v)) (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v))
    (wt : ∀ v, Y v → ℝ) : φ.w167355 S (fun v a => wt v (g v a)) ≤ φ.w167355 T wt := by
  classical
  refine φ.w017735 (fun v a b => if b = g v a then (if p v a then 1 else 0) else 0) (fun x => ?_) hS ?_
  · have := w713528 (fun v a => if p v a then (1 : ℚ) else 0) g T x
    rw [Fintype.prod_boole] at this
    push_cast
    refine Eq.trans ?_ this.symm
    split_ifs with h
    · rw [one_mul, h1 x h]
    · rw [zero_mul]
      exact not_not.1 fun hx => h (h0 x hx)
  · intro x z _ hz
    exact (sum_congr rfl fun v _ => by rw [(ite_ne_right_iff.1 (hz v)).1]).le

theorem w416846 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ} {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0)
    (p : ∀ v, Z v → Prop) (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = w857491 n T fun v => g v (z v)) (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) : φ.val R + w ≤ n * φ.w167355 T wt := by
  have h2 := φ.w230113 hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.w857242 hR (wt := 0) (w895879 := fun v a => ∑ i, wt v (g v a i)) (c := -w) fun z hz => by
    simpa using hw z hz
  rw [φ.w345339 hR] at h3
  rw [φ.w373042 hT] at h2
  linarith

theorem w918041 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ} {c : V → ℝ} (h : v036057 T wt n c ≠ 0) :
    φ.val (v036057 T wt n c) + ∑ v, c v ≤ n * φ.w167355 T wt :=
  φ.w416846 hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a) (fun _ hz => ite_eq_left hz)
    (fun _ hz => (ite_ne_right_iff.1 hz).1)
    fun _ hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 hz).1 v).ge

end w315049
end w357961.v174784
