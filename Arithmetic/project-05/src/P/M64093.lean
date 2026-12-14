module

public import P.M33831
public import Q.M29380

@[expose] public section

open Finset

namespace w357961.v294081

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : w552359.w662671 ℚ P → ℝ}

def w433162 (φ : w552359.w662671 ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (w552359.w482155 (push y T))

variable (h : w552359.w467740 φ) (y : V → P)
include h

theorem w060770 (T : (∀ v, X v) → ℚ) : 0 ≤ w433162 φ y T := h.v479103 _

theorem w369316 : w433162 φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem w105228 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ w433162 φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.v207317 _ (fun _ => t) ht

theorem w588679 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : v949032 S T) : w433162 φ y S ≤ w433162 φ y T :=
  h.v163401 (H.push y)

theorem w225097 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w433162 φ y (w595371 S T) = w433162 φ y S * w433162 φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.v121055 (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.v121055 (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem w020136 (T : (∀ v, X v) → ℚ) (n : ℕ) : w433162 φ y (w857491 n T) = w433162 φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.v121055 (fun _ x i v => x v i) fun _ => rfl
  · exact h.v121055 (fun _ x v i => x i v) fun _ => rfl

theorem w977440 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    w433162 φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, w433162 φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [w433162, this]
  exact h.v078602 s _

omit y in
theorem w952148 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    w433162 φ y (push f T) = w433162 φ (y ∘ f) T :=
  le_antisymm (h.v121055 (fun _ x v => x (f v) v) fun _ => rfl) (h.v121055 (fun _ x _ => x) fun _ => rfl)

theorem w852080 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : w433162 φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [w433162, this]
  exact h.w033326 p T

theorem w671536 [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    w433162 φ y (S + T) ≤
      max (w433162 φ y S) (w433162 φ y T) * w433162 φ y (w472680 (A := Bool) (univ : Finset V)) := by
  set u := w433162 φ y (w472680 (A := Bool) (univ : Finset V)) with hu
  set m := max (w433162 φ y S) (w433162 φ y T) with hm
  have hu1 : 1 ≤ u := w105228 h y (w842208 _)
  have hm1 : 1 ≤ m := (w105228 h y hS).trans (le_max_left ..)
  refine w552359.w216611 (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := w799316 S T n
  rw [← w020136 h, hW]
  refine (w977440 h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : w433162 φ y (w472680 (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← w020136 h]
    refine w588679 h y ((w314150 (B := Fin n → Bool) _ ?_).trans (w708650 _ n).2).v163401
    simpa using Nat.choose_le_two_pow n k
  refine (w588679 h y (hres k)).trans ?_
  rw [w225097 h, w225097 h, w020136 h, w020136 h, mul_pow, mul_comm (m ^ n)]
  have hS0 := w060770 h y S
  have w404670 := w060770 h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem w522670 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (w433162 φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, w369316 h, Real.log_zero]
  · rw [le_antisymm (w852080 h y T hy) (w105228 h y hT), Real.log_one]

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
    have h3 := one_pos.trans_le (w105228 h y (w842208 (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (w105228 h y hST)) (w671536 h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (w433162 φ y S) (w433162 φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  w995867 T y hy := w522670 h y T hy

end w357961.v294081
