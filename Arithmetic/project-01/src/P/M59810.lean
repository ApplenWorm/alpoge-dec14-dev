import P.M44601

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w105103

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem w449766 {A : Type} (t : v608917 p) {w : Matrix Bool A (v608917 p)} (hw : w012146 w) :
    w012146 (w019550 t w) := by
  unfold w012146 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (w019550 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [w019550, w771942, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have w333840 := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := w333840 false
  have h1 := w333840 true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem w473360 {n : ℕ} (j : Fin n) (l : ℕ) :
    w499190 (fun i => w685963 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold w499190 w685963
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem w386099 {n : ℕ} (j : Fin n) (l : ℕ) :
    w499190 (fun i => w685963 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold w499190 w685963
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have w713276 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [w713276]

theorem w393067 {n : ℕ} (j : Fin n) :
    w004246 (fun i => w685963 j (false, i)) fun i => w685963 j (true, i) := by
  intro l
  rw [w473360, w473360, w386099]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem w667023 {n : ℕ} (j : Fin n) (κ : ℝ) :
    w075803.v296260 n κ (fun i => w685963 j (false, i)) - w075803.v296260 n κ (fun i => w685963 j (true, i)) = κ := by
  have hX : w075803.v296260 n κ (fun i => w685963 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold w075803.v296260 w685963
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : w075803.v296260 n κ (fun i => w685963 j (true, i)) = (j : ℕ) * κ := by
    unfold w075803.v296260 w685963
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have w713276 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [w713276]
  rw [hX, hY]; ring

theorem w434263 {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}
    (hR : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
    {w w' : Matrix Bool A (v608917 p)} (j : Fin n) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) (hw' : w012146 w') :
    w225675 (ξ Z w (w685963 j)) = w225675 (ξ Z w' (w685963 j)) := by
  have h := hR.gram Z w (w685963 j) (w685963 j) w512847 hw
  have h' := hR.gram Z w' (w685963 j) (w685963 j) w512847 hw'
  rw [w539883.w206583] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (w539883.w603083 _) (w539883.w603083 _) two_ne_zero).1 h

theorem w457648 {X : Type*} [MetricSpace X] [w903466 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * w225675 x := by
  have h := w903466.w373261 c 1 x
  rw [one_smul] at h
  rw [h, w903466.w225675, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end w105103

open w105103 in
theorem w171303 : w105103 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s w512847 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (w685963 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) s w512847 hw inj
    (fun _ => w393067 j) hN hs
  have w297015 : ∀ t : v608917 p, w225675 (ξ Z (w019550 t w) (w685963 j)) = w225675 (ξ Z w (w685963 j)) :=
    fun t => w434263 hR Z j w512847 (w449766 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, w667023]
  change _ = ∑ v, w225675 (ξ Z w (w685963 j)) * (w225675 (ξ Z w (w685963 j)) -
    dist (c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) (ξ Z (w019550 (N v : v608917 p) w) (w685963 j))) - κ
  simp only [w457648 (hc _), w297015, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w439130.w906888.w565755.w569116
