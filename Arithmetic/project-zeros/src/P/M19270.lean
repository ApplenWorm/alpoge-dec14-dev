module

public import P.M37047
import P.M20026
import P.M54500

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem v949032.w720757 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      v949032 (w857491 n S) (w595371 (w472680 (A := Fin J) univ) (w857491 n T)) := by
  exact v651840.w429930 h0 h hη

namespace v412880
variable {P : Type} (F : v412880 P)

theorem w075261 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact v651840.w132032 F σ hw1
  · exact v651840.w823287 F σ hw hw1

theorem v964276 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (w156992 T m) ≤ (1 - r) * F.val (w156992 T y) + r * F.val (w156992 T y') := by
  obtain ⟨G, w417284, hG⟩ := F.w075261 (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← w417284]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (w156992 (w472680 (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← w153851, ← w153851]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.w707229 (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.w471543, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.v990159 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.v866139 (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.w201085 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (w156992 T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, w772218, Sum.elim_comp_inr] at hb
  have e : F.val (w156992 T m) = G.val (w156992 T (Sum.inl ∘ m)) := by rw [← w417284]; rfl
  linarith

end v412880

end w357961
