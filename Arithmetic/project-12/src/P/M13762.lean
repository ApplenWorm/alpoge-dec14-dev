module

public import P.M49933
public import P.M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem w944834 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace w315049
variable (φ : w315049 V)

theorem w051694 (T : (∀ v, X v) → ℚ) : φ.val (w857491 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : w857491 0 U ≠ 0 := fun h => by
    simpa [w857491] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (w857491 0 U) ≤ φ.val (w857491 0 W) :=
    φ.mono (w235441 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [w857491]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem w952450 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : v804236 c T n τ ≠ 0) : φ.val (v804236 c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (w393889 c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [w051694]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact w680411 hz (by simp [w857491])

def w627714 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
    φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem w627714.w719171 (h : φ.w627714 T wt s C)
    (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ w287727 wt fun v a => τ v a then v804236 (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then w857491 n T z else 0 := by
    rw [w567019 (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, w361913 (fun a => a) (z v) = fun a => (v530034 (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, w401327 (c := fun _ a => a) wt hz, ite_apply, w073928 _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, w202643 _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.v036057 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.v915263 h0)
  · rw [w277941] at h1
    have h2 := φ.w954380 hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem w627714.le (h : φ.w627714 T wt s C)
    (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine w944834 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : w821299 (w857491 m R) (fun _ => m * w) (w857491 (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : w821299 (w857491 m R) (fun _ => m * w) (w857491 m (w857491 n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.w857491 m
    refine hp.rename (fun v => (v431274 (X v) m n).symm) (fun z => by rw [← w444307]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← v274935]; simp).le
  have := h.w719171 hm (w825182 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem w807888 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ v804236 (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, w401327 wt (w906849 hz), mul_sum]
  refine add_le_add (φ.w952450 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem w571812 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.w627714 T wt (φ.w167355 T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [w401327 wt (w906849 hz)] using φ.w952450 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.w807888 T wt) ⟨n, τ, hn, h, rfl⟩)

theorem w101873 (hR : w821299 R (fun _ => w) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.w167355 T wt := (φ.w571812 T wt).le hR h0

theorem w616904 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = w857491 n T fun v => f v (x v)) (w221876 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.w167355 T wt :=
  φ.w101873 ((w821299.v419109 _ _).v663963 f p hR w221876 hw) h0

theorem w182352 (h0 : T ≠ 0) (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
    φ.val (v804236 (fun _ a => a) T n τ) + w287727 wt τ ≤ n * s) : φ.w167355 T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (w825182 h0 1)
    refine ⟨_, 1, fun v => w361913 (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← w073928 (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.w357961.v174784.w821299.v804236 {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {w413722 : (∀ v, Y v) → ℝ} (h : w821299 (w857491 n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U w413722) :
    w821299 (v804236 c T n τ) (fun _ => w287727 β τ) U w413722 :=
  h.v663963 (fun _ a => a) (fun v a => w361913 (c v) a = τ v) (fun _ => w073928 c T)
    (fun _ => w202643 c T) fun _ hx => (w401327 β hx).le

theorem w627714.w182352 {φ : w315049 V} (h : φ.w627714 T wt s C) (h0 : T ≠ 0) : φ.w167355 T wt ≤ s :=
  φ.w182352 h0 fun _ _ hp => h.le ((w821299.v419109 _ _).v804236 (fun _ a => a) wt) hp

end w315049
end w357961.v174784
