module

public import P.M33831
public import Q.M29380

@[expose] public section

open Finset

namespace w357961.v294081

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : w552359.w662671 ℚ P → ℝ}

def w433162 (φ : w552359.w662671 ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (w552359.w482155 (push y T))

variable (h : w552359.w467740 φ) (y : V → P)
include h

theorem w369316 : w433162 φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem w105228 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ w433162 φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.v207317 _ (fun _ => t) ht

theorem w588679 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : v949032 S T) :
    w433162 φ y S ≤ w433162 φ y T :=
  h.v163401 (H.push y)

theorem w225097 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w433162 φ y (w595371 S T) = w433162 φ y S * w433162 φ y T := by
  rw [w433162, w433162, w433162, ← h.mul']
  exact le_antisymm (h.v121055 (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.v121055 (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem w020136 (T : (∀ v, X v) → ℚ) (n : ℕ) : w433162 φ y (w857491 n T) = w433162 φ y T ^ n := by
  rw [w433162, w433162, ← h.pow]
  exact le_antisymm (h.v121055 (fun _ z i v => z v i) fun _ => rfl)
    (h.v121055 (fun _ w v i => w i v) fun _ => rfl)

theorem w977440 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    w433162 φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, w433162 φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [w433162, this]
  exact h.v078602 s _

omit y in
theorem w952148 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : w433162 φ y (push f T) = w433162 φ (y ∘ f) T :=
  le_antisymm (h.v121055 (fun _ z v => z (f v) v) fun _ => rfl) (h.v121055 (fun _ w _ => w) fun _ => rfl)

theorem w671536 [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    w433162 φ y (S + T) ≤
      max (w433162 φ y S) (w433162 φ y T) *
        w433162 φ y (w472680 (A := Bool) (univ : Finset V)) := by
  set m := max (w433162 φ y S) (w433162 φ y T)
  set u := w433162 φ y (w472680 (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (w105228 h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := w105228 h y (w842208 _)
  refine w552359.w216611 (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := w799316 S T n
  rw [← w020136 h y, hW]
  refine (w977440 h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (w588679 h y (hres k)).trans ?_
  rw [w225097 h, w225097 h, w020136 h, w020136 h]
  have h1 : w433162 φ y (w472680 (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (w588679 h y (w314150 (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).v163401).trans
      ((w588679 h y (w708650 (A := Bool) univ n).2.v163401).trans (w020136 h y _ n).le)
  have w404670 : 0 ≤ w433162 φ y T := h.v479103 _
  have hS0 : 0 ≤ w433162 φ y S := h.v479103 _
  have h2 : w433162 φ y S ^ k * w433162 φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ w404670 (le_max_right _ _) _) (pow_nonneg w404670 _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg w404670 _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem w522670 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (w433162 φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [w369316 h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (w105228 h y hT))).trans Real.log_one
  rw [w433162, this]
  exact h.w033326 p T

omit y in
noncomputable def w305224 : v412880 P where
  val x := Real.log (w433162 φ x.y x.T)
  zero y := by rw [w369316 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (w105228 h y hS)) (w588679 h y H)
  mul S T y hS hT := by
    rw [w225097 h, Real.log_mul (one_pos.trans_le (w105228 h y hS)).ne'
      (one_pos.trans_le (w105228 h y hT)).ne']
  push f T y _ := by rw [w952148 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [w522670 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (w105228 h y hS)
    have h2 := one_pos.trans_le (w105228 h y hT)
    have h3 :=
      one_pos.trans_le (w105228 h y (w842208 (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (w105228 h y hST))
      (w671536 h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (w433162 φ y S) (w433162 φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  w995867 T y hy := w522670 h y T hy

end w357961.v294081
