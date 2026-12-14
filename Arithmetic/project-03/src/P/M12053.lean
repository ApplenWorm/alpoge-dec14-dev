import P.M47429

noncomputable section
namespace w439130.V.w121505
open NumberField Module Height w439130.V.w618655
open Fintype (card)

namespace w109960

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem v986156 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem w216371 (a k : ℕ) : 0 < w353121 a k := by unfold w353121; positivity

theorem w220571 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold v992012 at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w340637 (a β : ℕ) : a ^ 2 ≤ w252182 a β := by
  unfold w252182
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem w928485 (a β : ℕ) : 0 < w252182 a β := by
  unfold w252182
  positivity

theorem w602090 (hM : w967228) (a β : ℕ) : w252182 a β ≤ w442725 a β := by
  unfold w442725
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem w070327 (hM : w967228) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (w216371 _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem w043312 (hM : w967228) (a β : ℕ) : w353121 (w442725 a β) 3 ≤ depth a β := by
  unfold depth
  exact (w220571 _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem w004502 (hM : w967228) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * w442725 a β ≤ w384430 a β := by
  unfold w384430
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (w070327 hM a β) (by omega))

theorem w071214 (hM : w967228) (a β : ℕ) : a ^ 2 ≤ w384430 a β :=
  ((w340637 a β).trans (w602090 hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (w070327 hM a β)))

end w109960

open w109960 in
theorem w999706 : w109960 := by
  unfold w109960
  intro hMin _ w251088 hM w736958 w390116
  unfold w032690
  intro F σ _ _ _ _ a β r R x V hP w513829
  generalize w094489 : ∑ i, logHeight₁ (x (.inl i)) = J at w513829 ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold w945854 at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have w147088 : a ^ 2 ≤ w442725 a β := (w340637 a β).trans (w602090 hM a β)
  have hpos : 0 < w442725 a β := (w928485 a β).trans_le (w602090 hM a β)
  have hE := w004502 (β := β) hM hτ
  obtain ⟨w862875, hs0, w712088⟩ := w251088.2
  have h0 := w712088 (w442725 a β) (w442725 a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * w442725 a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (w666759 hE)) w513829)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, w444377⟩ :=
    w736958 w862875 (w442725 a β) 2 (w442725 a β) (depth a β) J (σ × Fin (finrank ℚ F)) (w754674 x)
      (by rw [hs0, zero_add]; exact hτ.trans w147088) (w043312 hM a β) h0
  have w236722 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (w754674 x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have w159613 := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [w351061.ht, finrank_self, Nat.cast_one, div_one] at w159613
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at w159613
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      w094489 ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ w513829
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (w384430 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ w384430 a β := w071214 hM a β
          _ ≤ size (w384430 a β) := v986156 _
          _ ≤ 2 ^ size (w384430 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases w390116 F σ a β X' L' r J R x V 𝒢' c hP w444377 w236722 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine w211533 (Nat.pow_le_pow_right (by norm_num) (w666759 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * w442725 a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * w442725 a β := by ring
      _ ≤ w384430 a β := hE
  · exact Or.inr hx

end w439130.V.w121505
