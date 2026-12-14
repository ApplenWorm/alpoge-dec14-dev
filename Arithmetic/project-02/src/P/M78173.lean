module
public import P.M06506
public import P.M35036

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace w436414

open Classical in
def w095827 (r t : ℕ) (c : Fin (w364015 r t + 1)) : Finset (Fin (w364015 r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (v724479 r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem w331449 (c : Fin (w364015 r t + 1)) :
    w095827 r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold w095827
  split_ifs with h
  · simp [h]
  · simp [h]

theorem w993388 {c n : Fin (w364015 r t + 1)} (h : n ∈ w095827 r t c) :
    n = v724479 r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold w095827 at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem w962522 {c : Fin (w364015 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    v724479 r t (index r t c).2.1 (index r t c).2.1 none ∈ w095827 r t c := by
  simp [w095827, hc]

theorem w657821 {c : Fin (w364015 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ w095827 r t c := by
  simp [w095827, hc]

theorem w262923 {c : Fin (w364015 r t + 1)} (m : Fin (r + 1))
    (h : v724479 r t (index r t c).1 m (index r t c).2.2 ∈ w095827 r t c) :
    v724479 r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(w331449 c).2 hc] at h
  rcases w993388 h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := w927926 h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := w927926 h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def w155584 (c : Fin (w364015 r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (w364015 r t + 1)) k)
    (κ : Fin t → k) : Fin (w364015 r t + 1) → MvPolynomial (Fin (w364015 r t + 1)) k :=
  ∑ m, Pi.single (v724479 r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (v724479 r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (v724479 r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem w262853 (c : Fin (w364015 r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (w364015 r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (w364015 r t + 1)) : (w155584 c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (w364015 r t + 1)) (p : MvPolynomial (Fin (w364015 r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (v724479 r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (w364015 r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [w155584, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem w469669 {L : Type} [Field L] [Algebra k L] {c : Fin (w364015 r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (w364015 r t + 1)) k)
    (κ : Fin t → k) {x : Fin (w364015 r t + 1) → L} (y : Fin (w364015 r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (v724479 r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    w398704 (d + 1) (w155584 c d Q κ) (w095827 r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (v724479 r t (index r t c).1 m (index r t c).2.2) -
          x (v724479 r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (v724479 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (v724479 r t (index r t c).2.1 (index r t c).2.1 none) /
              x (v724479 r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if v724479 r t (index r t c).1 m (index r t c).2.2 ∈ w095827 r t c then
      x c / x (v724479 r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [w262923 m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ w095827 r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [w155584, w544050, w111099, w100406, w393709, hw, hcc,
    if_pos (w962522 hc), if_pos (w657821 hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end w436414
end w387988.w430892
