module
public import P.M26065
public import P.M60441
public import P.M97304
public import P.M07945
public import P.M82320
public import P.M58997
public import P.M88703
public import P.M59365
public import P.M22007
public import P.M67120

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

namespace w166798

theorem w919474 {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w370131 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e) (he : e ≤ e') :
    w623087 y y' e' := fun X hX => (h X hX).trans he

theorem w781028 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • w381257 s x = w381257 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [w903466.w658576, ih]

theorem w217935 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : v527728 f) (G : ∀ α, w889322 w (Γ α)) :
    w623087 (w889322.smul c (v663963 f hf (w889322.v361912 G))) (v663963 f hf (w889322.v361912 fun α => w889322.smul c (G α))) 0 := by
  intro X _
  show dist (c • w381257 Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (w381257 Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [w781028, dist_self]

theorem w678075 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : v527728 f) (z : Fin k → w889322 w Γ) :
    w623087 (v477383.w482450 hν pt t R fun v => v663963 f hf (z v)) (v663963 f hf (v477383.w482450 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem w186084 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem w190750 (i : Fin 3) : ∀ u : ℤ, w071925 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [w071925] at hu <;> subst hu <;> norm_num

end w166798

open w166798 in
theorem w150441 {sc : w816080} (w890153 : w648824.w841544 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, w849085 sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.w514595 sc q (a φ))
    (w062960 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (w463900 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (w070453 : sc.T ≤ ϖ) (w482701 : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    w623087 (w966174 ϖ R₁ fun v => v173046.v493246 (fun _ : Φ × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Φ × Fin (m + 1) => q) (w794213 k v) fun α => J α.1))
      (v663963 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q')
        (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
        (w889322.v361912 fun φ => w002081 m k (J φ) q' ϖ R'))
      (w648824.v670591 sc 6) ∧
    ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Φ × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Φ × Fin (m + 1) => q) (w794213 k v) fun α => J α.1))) (R₁ / ϖ) (w648824.v670591 sc 5) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w678375 : (0 : ℝ≥0) < ϖ := by exact_mod_cast w845218
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w351557 : ∀ v : v617641, ((w364621 v : ℝ≥0) : ℝ) + m + ((w794213 k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [w364621, w794213] <;> linarith
  have w377333 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have w181890 : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ w845218, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast w181890) w845218.le)
  refine ⟨?_, fun v w573381 => v468098.w963775.w186290
    (v173046.w341179 (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') w890153 v w573381
      (w794213 k v) (w364621 v) (w351557 v) (fun α => J α.1) (fun _ => hq') (fun _ => w463900) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), w790130 (w889322.smul (w364621 (w071925 i))
      (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') (w071925 i) (w794213 k (w071925 i))
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k (w071925 i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (w648824.v670591 sc 5) := fun i φ =>
    v468098.w963775.w186290
      (v173046.w341179 (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') w890153
        (w071925 i) (w190750 i) (w794213 k (w071925 i)) (w364621 (w071925 i)) (w351557 _) (fun _ => J φ)
        (fun _ => hq') (fun _ => w463900) w377333) hG'
  have h1 : ∀ v : v617641, w623087
      (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Φ × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Φ × Fin (m + 1) => q) (w794213 k v) fun α => J α.1)))
      (v663963 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q')
        (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
        (w889322.v361912 fun φ => w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
          (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := v173046.w074270 (q' := fun _ : Φ × Fin (m + 1) => q') v (w794213 k v)
      (w172387 (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => w889322.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + w794213 k v) (J α.1).tow223076.tow889322))
    have e2 := v173046.w569788 (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (w794213 k v) (fun φ => w889322.v361912 fun β : Unit × Fin (m + 1) =>
        w889322.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + w794213 k v) (J φ).tow223076.tow889322)
    have w694113 := w623087.smul (w364621 v) (w919474 e1 e2)
    have w033666 := w919474 w694113 (w217935 (w364621 v) _ (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J φ)))
    exact w370131 w033666 (by simp)
  have s2 := w623087.smul 3 (w623087.w482450 w999859 w186084 (by norm_num) w678375 R₁ fun i => h1 (w071925 i))
  have w624511 := w623087.smul 3 (w678075 w999859 (1, 0) ϖ R₁ _
    (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
    fun i => w889322.v361912 fun φ => w889322.smul (w364621 (w071925 i)) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') (w071925 i)
      (w794213 k (w071925 i)) (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k (w071925 i)) fun _ => J φ)))
  have w886459 := w623087.smul 3 (w623087.v663963 (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
    (w253849 w999859 w186084 (by norm_num) w678375 hR₁ _ fun i φ => hz i φ))
  have w407511 := w217935 3 _ (v477383.w546029 (v173046.w919121 fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => v477383.w482450 w999859 (1, 0) ϖ R' fun i => w889322.smul (w364621 (w071925 i))
      (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') (w071925 i) (w794213 k (w071925 i))
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k (w071925 i)) fun _ => J φ)))
  refine w370131 (w919474 (w919474 (w919474 s2 w624511) w886459) w407511) ?_
  obtain ⟨w623347, w747348, -, -, -, -⟩ := v173046.w658928.w170040 w890153
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by rw [v173046.w658928.w380527]; exact Real.rpow_nonneg (by linarith) _
  have w133930 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    rw [v173046.w658928.w380527, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) w070453
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have w819175 : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have w802658 : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : w648824.v670591 sc 5 * Fintype.card Φ ≤ w648824.v670591 sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC w337467]
  have w066881 : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ w648824.v670591 sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC w802658, mul_le_mul_of_nonneg_right (hinv.trans w133930)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have w727708 : 0 ≤ w648824.v670591 sc 6 := by rw [v173046.w658928.w380527]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, w747348]

end w920300.v359527
