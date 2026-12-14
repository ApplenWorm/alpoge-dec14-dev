import P.M35364
import P.M44469

noncomputable section
namespace w439130.w285463
open w705092 Module NumberField Polynomial

theorem w693962 {G G' : ℕ → ℕ} (fin : w679749) (w395860 : w031686) (le : ∀ s, G' s ≤ G s)
    (lines : ∀ s : ℕ, ∀ n ≤ s, w341530 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (G s))
    (w150829 : ∀ s g n : ℕ, 0 < g → g + n ≤ s → w199020 g n s (1 / (s + 1)) (G' s)) : w245319 G := by
  intro s F _ _ P deg sum
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have key (B : ℕ) (hB : B ≤ G s) : bound (fin F P).toFinset (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B ≤
      finrank ℚ F * ((1 + 1 / (s + 1)) * P.v579723 + G s) := by
    rw [(w953662 (fin F P) _ _).2, mul_add (finrank ℚ F : ℝ)]
    exact add_le_add le_rfl ((Nat.cast_le.2 hB).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
  have good := (w953662 (fin F P) 0 0).1
  refine ⟨fun E _ _ _ u f n α hu hf => ?_, fun j I pos hj hI => ?_⟩
  · have card : n = P.v838020 := by
      rw [← (((w395860 F).1 P).2 u f hu).2, ← natDegree_map (algebraMap F E), hf, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1
      ((lines s n (by omega) F E P u f α _ deg hu hf good).trans (key _ le_rfl))
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank] at this
  · obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := w150829 s _ _ pos sum F P j I _ deg rfl rfl hj hI good
    exact ⟨E, _, ‹_›, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (key _ (le s)) (Nat.cast_nonneg _))⟩

theorem w961551 {G : ℕ → ℕ} (w551448 : w871506) (w739387 : w245319 G) : w369725 G := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, w649625, -, hk, w063158, all⟩
  obtain ⟨c', hc⟩ := w551448 γ (n - 1) (by omega) Φ ν ν' s r k w649625 hk w063158
  refine ⟨c + c', fun d F _ _ deg le P gen card => ?_⟩
  obtain ⟨w, hw, w305471⟩ := all F P gen card
  linarith [(abs_le.1 w305471).2, hc F P w gen hw _ (w739387 d F P deg (by omega))]

theorem w464388 {G : ℕ → ℕ} (h : ∀ b, b < G b) (b : ℕ) : G b ≤ V.w618655.w126701 G b := by
  have le (n b : ℕ) : b ≤ G^[n] b := Function.id_le_iterate_of_id_le (fun b => (h b).le) n b
  have pos : 0 < G^[99] b := ((Nat.zero_le b).trans_lt (h b)).trans_le (le 98 (G b))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 pos
  rw [V.w618655.w126701, hn]
  exact le n (G b)

theorem w450106 (n b : ℕ) : w906611 n b ≤ w906611 (n + 1) b := by
  have succ (n : ℕ) : w906611 (n + 1) = V.w618655.w126701 (w906611 n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : ∀ b, b < w906611 n b := by
    induction n with
    | zero => exact fun b => (Nat.le_add_right b 5).trans_lt (lt_ack_right _ _)
    | succ n ih => exact fun b => succ n ▸ (ih b).trans_le (w464388 ih b)
  exact succ n ▸ w464388 (lt n) b

end w439130.w285463
