module

public import P.M37047
import P.M20026
import P.M54500

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem v949032.w720757 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      v949032 (w857491 n S) (w595371 (w472680 (A := Fin J) univ) (w857491 n T)) :=
  v651840.w429930 h0 h hη

namespace v412880
variable {P : Type} (F : v412880 P)

theorem w075261 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [v651840.w132032 F σ hw1, v651840.w823287 F σ hw hw1]

theorem v964276 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (w156992 T m) ≤ (1 - r) * F.val (w156992 T y) + r * F.val (w156992 T y') := by
  obtain ⟨G, hG, hle⟩ := F.w075261 (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have w536946 : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, w153851]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (w156992 (w472680 (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.w153851, ← F.w153851]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.w471543] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.w471543] using hd (.inr v) (.inl (y' v))
    have w881442 := G.w707229 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [w536946] at w881442
    have cn := G.v990159 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [w536946]; linarith)
      (by rw [w536946]; linarith) (.inl (m v))
    rw [w536946, w536946, w536946, (h v).1, F.v866139 (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have w399197 := G.w201085 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have w107972 := hle (w156992 T Sum.inr)
  rw [Fintype.sum_bool] at w107972
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at w399197
  calc F.val (w156992 T m) = G.val (w156992 T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (w156992 T Sum.inr) := w399197
    _ ≤ r * F.val (w156992 T y') + (1 - r) * F.val (w156992 T y) := w107972
    _ = _ := add_comm ..

end v412880

end w357961
