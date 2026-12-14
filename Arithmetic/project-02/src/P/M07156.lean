import P.M97857
import P.M04593
import P.M21553

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w458377 : w247326 := by
  intro hp w723876 w613781 en w592866 w425014 w991681 le g L
  obtain ⟨A, hA, w425014⟩ := w425014 L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : v359387 X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en w687479 K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := w613781 w687479 K X s b hb L 1 M Q g f one_pos hL hQ (v359387.v509008 hf)
  obtain ⟨r1, r2⟩ := w723876 w687479 (Fin M) g (w479701 Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, w512847⟩ := w693740 hp
    (insert ((w479701 Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, w624511, w886459⟩ := w592866 E T
  have hr (j : Fin g) : v869863 T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.v333875 (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, w911673⟩ : Q (σ j) ∈ w623496 X b L := hQ ▸ ⟨_, rfl⟩
    exact w425014 E T s b i i' l _ (by unfold w514595 at hL; omega) h5 (fun i => w512847 _ (by simp)) w911673 h4
  obtain ⟨a1, a2⟩ := w886459 _ (w512847 _ (Finset.mem_insert_self _ _))
  obtain ⟨w747348, w583709⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := w624511 (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ w747348 c1
  have key (v : AbsoluteValue w687479 ℝ) : -Real.log (w860467 v X b L 1 f) ≤ -1 * Real.log (v ((w479701 Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← w991681 w687479 K X s b hb L 1 M Q g f one_pos hL hQ (v359387.v509008 hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => w512847 a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => w512847 a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, w583709, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end w439130.w893729.v999155
