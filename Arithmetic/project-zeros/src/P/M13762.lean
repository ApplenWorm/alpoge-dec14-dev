module

public import P.M49933
public import P.M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem w944834 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace w315049
variable (φ : w315049 V)

theorem w051694 (T : (∀ v, X v) → ℚ) : φ.val (w857491 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : w356815 (w857491 0 U) (w857491 0 W) :=
    w235441 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [w857491]) (by simp)
  have h0 : w857491 0 (w857491 0 T) ≠ 0 := fun h => by simpa [w857491] using congrFun h fun _ i => i.elim0
  have h1 : w857491 0 T ≠ 0 := fun h => by simpa [w857491] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (w857491 0 T)) h1) (this ▸ φ.mono (z (w857491 0 T) T) h0)

theorem w952450 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : v804236 c T n τ ≠ 0) : φ.val (v804236 c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (w393889 c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w051694]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => w680411 hz ?_
  simp [hT, w857491, hn.ne']

def w627714 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
    φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem w627714.w719171 (h : φ.w627714 T wt s C)
    (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ w287727 wt fun v l => (τ v l : ℕ) then v804236 (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, w361913 (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [w202643 _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then w857491 n T z else 0 := by
    have ht : ∀ v, w361913 (fun a => a) (z v) = fun l => (v530034 (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [w567019 _ hU, ← w401327 wt ht]
    simp only [U]; split_ifs <;> simp [w073928 _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.v036057 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.v915263 h0)
  rw [w277941] at hb
  linarith [φ.w954380 hA h0]

theorem w627714.le (h : φ.w627714 T wt s C)
    (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine w944834 (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.w857491 m).rename (fun v => (v431274 (X v) m n).symm) (U := w857491 (m * n) T)
    (w413722 := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← w444307]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (v274935 (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.w719171 hm (w825182 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem w807888 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ v804236 (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), w401327 wt (w906849 hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.w952450 hp]

theorem w571812 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.w627714 T wt (φ.w167355 T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [w401327 wt (w906849 hz)] using φ.w952450 hp
  have : _ ≤ φ.w167355 T wt := le_csSup (φ.w807888 T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem w101873 (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.w167355 T wt :=
  (φ.w571812 T wt).le hR h0

theorem w616904 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = w857491 n T fun v => f v (x v))
    (w221876 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.w167355 T wt :=
  φ.w101873 ((w821299.v419109 _ _).v663963 f p hR w221876 hw) h0

theorem w182352 (h0 : T ≠ 0) (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
    φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * s) : φ.w167355 T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => w361913 (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [w073928 (τ := fun v => w361913 (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, w857491,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.w357961.v174784.w821299.v804236 {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {w413722 : (∀ v, Y v) → ℝ}
    (h : w821299 (w857491 n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U w413722) :
    w821299 (v804236 c T n τ) (fun _ => w287727 β τ) U w413722 :=
  h.v663963 (fun _ a => a) (fun v a => w361913 (c v) a = τ v) (fun _ hx => w073928 c T hx)
    (fun _ hx => w202643 c T hx) fun _ hx => (w401327 β hx).le

theorem w627714.w182352 {φ : w315049 V} (h : φ.w627714 T wt s C) (h0 : T ≠ 0) :
    φ.w167355 T wt ≤ s :=
  φ.w182352 h0 fun n _ hp => h.le ((w821299.v419109 (w857491 n T) _).v804236 (fun _ a => a) wt) hp

end w315049
end w357961.v174784
