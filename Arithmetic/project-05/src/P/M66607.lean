import P.M62387
import P.M36197
import P.M83757
import P.M09342
import P.M62478

namespace w439130.v298554
open E v896959

theorem w742652 : w456378 := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w622566 _ _
  refine v569708 F.w288696 F.w781435 A.w835963 v692232.v356608 _ _ d t _ _ hd (v692232.w351475 (w900349 v692232.v356608 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := w875755 v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t))
    (v692232.w807173 (w900349 v692232.v356608 d t)) hd (w619629 d t)
  have hcard : Fintype.card (v574918 (w807948 d t)) = 17 + 3 * w807948 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ v022429 d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show w763284 d (v574918 (w807948 d t)) (Fin 7) (v692232.w053105 (w900349 v692232.v356608 d t) + 1) (d + 1)
    (w500368 d (w807948 d t) v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t)) (v692232.w807173 (w900349 v692232.v356608 d t)))
    (B (v022429 d t) (w949398 (w500368 d (w807948 d t) v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t))
      (v692232.w807173 (w900349 v692232.v356608 d t)))))
    ((B (v022429 d t) (w949398 (w500368 d (w807948 d t) v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t))
      (v692232.w807173 (w900349 v692232.v356608 d t)))) + 1) *
      w949398 (w500368 d (w807948 d t) v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t)) (v692232.w807173 (w900349 v692232.v356608 d t))))
  generalize w500368 d (w807948 d t) v692232.v356608 (w900349 v692232.v356608 d t) (v692232.w053105 (w900349 v692232.v356608 d t)) (v692232.w807173 (w900349 v692232.v356608 d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := w054233.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  have hle : v022429 d t ≤ w949398 k := by
    refine max_le ?_ (h4.trans w058584)
    rw [← hcard]
    calc Fintype.card (v574918 (w807948 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ w949398 k := hs
  exact w054233.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (v022429 d t) (w949398 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end w439130.v298554
