import P.M40932
import P.M15990
import P.M97048
import P.M34347
import P.M50788

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w545413 {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (w787420 β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : w787420 β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold w787420
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem w881227 {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : w467722 u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = w321188 β' Q' m)
    (w918091 : ∀ j, β' j ≠ 0) (i : Fin s) : w787420 β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have w455385 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, w918091⟩
  have hz := v450144 w616125 S h0
    (fun b => w787420 β Q b - w787420 β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, w722798 β Q S hmem,
        w722798 β' Q' S w455385, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← w993574 Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem w733533 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : w019829 k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : w467722 u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, w365541⟩ := w017364 k H a u hu
  have w107972 : ∀ m, (u (L * m + r) : ℂ) =
      w321188 (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (w365541 (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold w321188
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have w713276 : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← w881227 h w107972 w713276 i]
  exact w545413 _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem w890083 :
    ∀ a init : List ℤ, w622670 a init → w820725 a init ∧
      w368302 (fun _ β Q => w146320 β Q = 0) a.length (w875853 a init) := by
  intro a init h
  have hrec : w820725 a init := ⟨h.1, h.2.2⟩
  obtain ⟨w745081, h0, ha, hi⟩ := w419998 a init hrec
  have hs : w019829 a.length (w029831 a init) (fun i => a.get i)
      (w875853 a init) := ⟨w745081, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q w365541 _
  show ((w141269 β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (w733533 hs w365541 i).le)

theorem w250215 :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w622670 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m) := by
  obtain ⟨f, hf, w554030⟩ := w295491.1
  exact ⟨f, hf, fun a init h =>
    w554030 a init (w890083 a init h).1 (w890083 a init h).2⟩

theorem w232450 :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, w622670 a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ w875853 a init m) := by
  obtain ⟨g, hg, w554030⟩ := w295491.2
  exact ⟨g, hg, fun a init h =>
    w554030 a init (w890083 a init h).1 (w890083 a init h).2⟩

end w439130.v447140.v204334
