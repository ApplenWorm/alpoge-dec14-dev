import P.M78966

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w471886

variable {p : ℕ} [Fact p.Prime]

theorem w698487 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : v608917 p) {M : Matrix σ A (v608917 p)} (hM : w012146 M) :
    w012146 (w771942 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold w012146 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → w080701.w702044 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w771942, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def w162654 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : v608917 p) (w : Matrix σ A (v608917 p))
    (S : Finset B) : Matrix σ A (v608917 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem w049115 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : v608917 p) (w : Matrix σ A (v608917 p))
    (S : Finset B) : w162654 top bot t w S = w771942 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [w162654, w771942]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem w124010 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : v608917 p) {w : Matrix σ A (v608917 p)} (hw : w012146 w)
    (S : Finset B) : w012146 (w162654 top bot t w S) := by
  rw [w049115]
  refine w698487 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem w310512 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : v608917 p) (w : Matrix σ A (v608917 p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : w162654 top bot t w (insert β S) =
      (w162654 top bot t w S).updateRow (top β)
        (w162654 top bot t w S (top β) + ((p : v608917 p) ^ 0 * t) • w162654 top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [w162654, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem w063364 [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n}
    {κ : ℝ} {ζ : w745122 W n} (hR : w970193 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (t : v608917 p)
    (b : σ × Fin n → ℝ≥0) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (w771942 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (w162654 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [w162654]
    | insert β S hβ ih =>
      have w713276 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [w310512 hinj t w hβ, hR.w381272 Z _ b (top β) (bot β) 0 t w713276 w512847 (w124010 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : w771942 top bot t w = w162654 top bot t w Finset.univ := by
    ext α l
    simp only [w771942, w162654]
  rw [hu]
  exact key _

end w471886

theorem w619337 : w471886 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b w512847 hw hinj hb
  have w800729 : ∀ t, ξ Z (w771942 top bot t w) b = ξ Z w b := fun t =>
    w471886.w063364 hR Z w top bot t b w512847 hw hinj hb
  have hm : w202788 κ top bot b = 0 := by
    unfold w202788
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨w080701.w564828.w748948 _, ?_, ?_, ?_⟩
  · rw [w904492.w628217.w714518, w800729]
  · exact Eventually.of_forall fun t => by rw [w904492.w628217.w714518, w800729]
  · simp only [w800729, hm, w904492.w628217.w075439, w904492.w628217.v201174, w904492.w628217.w060490, ENNReal.toReal_zero, sub_zero, le_refl]

end w439130.w906888.w565755.w569116
