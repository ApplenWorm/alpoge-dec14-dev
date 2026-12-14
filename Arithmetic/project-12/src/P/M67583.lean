module

public import Mathlib

@[expose] public section

open Finset
open scoped ENNReal
namespace w357961.v174784.w054954

variable {L : Type*} [Lattice L]

def v574150 (z : ℕ → L) (n : ℕ) (y : L) : ℕ → L
  | 0 => if 0 < n then z 0 ⊓ y else y
  | m + 1 => if m + 1 < n then (z m ⊔ y) ⊓ z (m + 1) else z m ⊔ y

theorem w073362 (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) {z : ℕ → L}
    (hz : ∀ m, z m ≤ z (m + 1)) (y : L) (n : ℕ) :
    ∑ m ∈ range (n + 1), f (v574150 z n y m) ≤ ∑ m ∈ range n, f (z m) + f y := by
  induction n with
  | zero => simp [v574150]
  | succ n ih =>
    have w800715 : ∑ m ∈ range n, f (v574150 z (n + 1) y m) = ∑ m ∈ range n, f (v574150 z n y m) := by
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.1 hm
      cases m with
      | zero => simp [v574150, hm]
      | succ m => simp [v574150, hm, hm.trans n.lt_succ_self]
    have w424931 : f (v574150 z (n + 1) y n) + f (v574150 z (n + 1) y (n + 1)) ≤ f (v574150 z n y n) + f (z n) := by
      cases n with
      | zero => simpa [v574150, add_comm] using hf (z 0) y
      | succ n =>
        have e : z n ⊔ y ⊔ z (n + 1) = z (n + 1) ⊔ y := by
          rw [sup_right_comm, sup_eq_right.2 (hz n)]
        simpa [v574150, add_comm, e] using hf (z n ⊔ y) (z (n + 1))
    rw [sum_range_succ] at ih
    rw [sum_range_succ, sum_range_succ, sum_range_succ, w800715, add_assoc]
    calc _ ≤ ∑ m ∈ range n, f (v574150 z n y m) + (f (v574150 z n y n) + f (z n)) := by gcongr
      _ = ∑ m ∈ range n, f (v574150 z n y m) + f (v574150 z n y n) + f (z n) := by rw [add_assoc]
      _ ≤ ∑ m ∈ range n, f (z m) + f y + f (z n) := by gcongr
      _ = _ := by rw [add_right_comm]

structure w294621 (x y : ℕ → L) (p q : ℕ) (z : ℕ → L) : Prop where
  le : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j = m → x i ⊓ y j ≤ w) → (∀ i < p, i + q = m → x i ≤ w) →
    (∀ j < q, p + j = m → y j ≤ w) → z m ≤ w
  ge : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j + 1 = m → w ≤ x i ⊔ y j) → (m < p → w ≤ x m) →
    (m < q → w ≤ y m) → w ≤ z m

variable {x y z : ℕ → L} {p q : ℕ}

theorem w294621.v528829 (h : w294621 x y p q z) (hx : Monotone x) {i : ℕ} (hi : i < p) : x i ≤ z (i + q) :=
  h.ge _ (by omega) _ (fun i' _ j hj e => (hx (by omega)).trans le_sup_left) (fun _ => hx (by omega))
    (fun hq => by omega)

theorem w294621.mono (h : w294621 x y p q z) (hx : Monotone x) (hy : Monotone y) {m : ℕ} (hm : m + 1 < p + q) :
    z m ≤ z (m + 1) := by
  refine h.le m (by omega) _ (fun i hi j hj e => ?_) (fun i hi e => ?_) (fun j hj e => ?_)
  · refine h.ge _ hm _ (fun i' _ j' _ e' => ?_) (fun _ => inf_le_left.trans (hx (by omega)))
      (fun _ => inf_le_right.trans (hy (by omega)))
    rcases le_total i i' with hi' | hi'
    · exact inf_le_left.trans ((hx hi').trans le_sup_left)
    · exact inf_le_right.trans ((hy (by omega)).trans le_sup_right)
  · exact h.ge _ hm _ (fun i' _ j' _ e' => (hx (by omega)).trans le_sup_left) (fun _ => hx (by omega))
      (fun _ => by omega)
  · exact h.ge _ hm _ (fun i' _ j' _ e' => (hy (by omega)).trans le_sup_right) (fun _ => by omega)
      (fun _ => hy (by omega))

variable [IsModularLattice L]

theorem w294621.v418865 (h : w294621 x y p q z) (hy : Monotone y) {m : ℕ} (hm : m < p + q) {w : L}
    (h₁ : ∀ i < p, ∀ j < q + 1, i + j = m → x i ⊓ y j ≤ w) (h₃ : ∀ j < q + 1, p + j = m → y j ≤ w) :
    z m ⊓ y q ≤ w := by
  by_cases hq : q ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + q := ⟨m - q, by omega⟩
    have hz : z (i + q) ≤ w ⊓ y q ⊔ x i := by
      refine h.le _ hm _ (fun i' hi' j hj e => le_sup_of_le_left (le_inf (h₁ i' hi' j (by omega) e) ?_))
        (fun i' _ e => by obtain rfl : i' = i := by omega
                          exact le_sup_right)
        (fun j hj e => le_sup_of_le_left (le_inf (h₃ j (by omega) e) (hy hj.le)))
      exact inf_le_right.trans (hy hj.le)
    calc z (i + q) ⊓ y q ≤ (w ⊓ y q ⊔ x i) ⊓ y q := by gcongr
      _ = w ⊓ y q ⊔ x i ⊓ y q := sup_inf_assoc_of_le _ inf_le_right
      _ ≤ w := sup_le inf_le_left (h₁ i (by omega) q (by omega) rfl)
  · exact inf_le_left.trans <| h.le m hm w (fun i hi j hj e => h₁ i hi j (by omega) e) (fun i _ e => by omega)
      (fun j hj e => h₃ j (by omega) e)

theorem w294621.v574150 (h : w294621 x y p q z) (hx : Monotone x) (hy : Monotone y) :
    w294621 x y p (q + 1) (v574150 z (p + q) (y q)) where
  le m hm w h₁ h₂ h₃ := by
    cases m with
    | zero =>
      simp only [w054954.v574150]
      split_ifs with h0
      · exact h.v418865 hy h0 h₁ h₃
      · exact h₃ q (by omega) (by omega)
    | succ m =>
      have hz : z m ≤ w := h.le m (by omega) w
        (fun i hi j hj e => (inf_le_inf_left _ (hy j.le_succ)).trans (h₁ i hi (j + 1) (by omega) (by omega)))
        (fun i hi e => h₂ i hi (by omega))
        (fun j hj e => (hy j.le_succ).trans (h₃ (j + 1) (by omega) (by omega)))
      simp only [w054954.v574150]
      split_ifs with h0
      · rw [sup_inf_assoc_of_le _ (h.mono hx hy h0), inf_comm]
        exact sup_le hz (h.v418865 hy h0 h₁ h₃)
      · exact sup_le hz (h₃ q (by omega) (by omega))
  ge m hm w h₁ h₂ h₃ := by
    have hz : m < p + q → w ≤ z m := fun h0 =>
      h.ge m h0 w (fun i hi j hj e => h₁ i hi j (by omega) e) h₂ (fun hq => h₃ (by omega))
    cases m with
    | zero =>
      have hy0 : w ≤ y q := (h₃ (by omega)).trans (hy (by omega))
      simp only [w054954.v574150]
      split_ifs with h0
      exacts [le_inf (hz h0) hy0, hy0]
    | succ m =>
      have hw : w ≤ z m ⊔ y q := by
        by_cases hq : q ≤ m
        · obtain ⟨i, rfl⟩ : ∃ i, m = i + q := ⟨m - q, by omega⟩
          exact (h₁ i (by omega) q (by omega) rfl).trans (sup_le_sup_right (h.v528829 hx (by omega)) _)
        · exact le_sup_of_le_right ((h₃ (by omega)).trans (hy (by omega)))
      simp only [w054954.v574150]
      split_ifs with h0
      exacts [le_inf hw (hz h0), hw]

theorem w014752 (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (hx : Monotone x)
    (hy : Monotone y) (p q : ℕ) : ∃ z, w294621 x y p q z ∧
      ∑ m ∈ range (p + q), f (z m) ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) := by
  induction q with
  | zero =>
    refine ⟨x, ⟨fun m hm w _ h₂ _ => h₂ m hm rfl, fun m hm w _ h₂ _ => h₂ hm⟩, by simp⟩
  | succ q ih =>
    obtain ⟨z, hz, hs⟩ := ih
    let z' : ℕ → L := fun m => z (min m (p + q - 1))
    have he : ∀ m < p + q, z' m = z m := fun m hm => by simp only [z']; rw [min_eq_left (by omega)]
    have hz' : w294621 x y p q z' :=
      ⟨fun m hm => he m hm ▸ hz.le m hm, fun m hm => he m hm ▸ hz.ge m hm⟩
    have hmono : ∀ m, z' m ≤ z' (m + 1) := fun m => by
      by_cases hm : m + 1 < p + q
      · exact hz'.mono hx hy hm
      · simp only [z']; rw [min_eq_right (by omega), min_eq_right (by omega)]
    refine ⟨_, hz'.v574150 hx hy, (w073362 f hf hmono (y q) (p + q)).trans ?_⟩
    rw [sum_range_succ, ← add_assoc, sum_congr rfl fun m hm => congrArg f (he m (mem_range.1 hm))]
    gcongr

theorem w407424 {a b : ℕ → L} (ha : Monotone a) (hb : Antitone b) {u w : L} (n : ℕ)
    (hu : ∀ i ≤ n, u ≤ a i ⊔ b (i + 1)) (h0 : a 0 ≤ w) (hw : ∀ i ≤ n, a i ⊓ b i ≤ w) : u ≤ w ⊔ b (n + 1) := by
  have key : ∀ k ≤ n, u ≤ w ⊓ a k ⊔ b (k + 1) := fun k hk => by
    induction k with
    | zero => exact (hu 0 hk).trans (sup_le_sup_right (le_inf h0 le_rfl) _)
    | succ k ih =>
      have h₁ : w ⊓ a k ≤ a (k + 1) ⊔ b (k + 1 + 1) := le_sup_of_le_left (inf_le_right.trans (ha k.le_succ))
      calc u ≤ (w ⊓ a k ⊔ b (k + 1)) ⊓ (a (k + 1) ⊔ b (k + 1 + 1)) := le_inf (ih (by omega)) (hu _ hk)
        _ = w ⊓ a k ⊔ (b (k + 1 + 1) ⊔ a (k + 1) ⊓ b (k + 1)) := by
          rw [sup_inf_assoc_of_le _ h₁, inf_comm (b (k + 1)), sup_comm (a (k + 1)),
            sup_inf_assoc_of_le _ (hb (k + 1).le_succ)]
        _ ≤ w ⊓ a (k + 1) ⊔ b (k + 1 + 1) :=
          sup_le (le_sup_of_le_left (inf_le_inf_left _ (ha k.le_succ)))
            (sup_le le_sup_right (le_sup_of_le_left (le_inf (hw _ hk) inf_le_left)))
  exact (key n le_rfl).trans (sup_le_sup_right inf_le_left _)

end w357961.v174784.w054954
