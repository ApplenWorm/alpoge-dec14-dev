module

public import P.M35571
public import P.M04763
import P.M13128

@[expose] public section

open Finset Filter

namespace w357961

namespace w080086

theorem w734935 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def w377055 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) : ℤ :=
  ∑ w951961, ∑ i₂₃, ∑ w081904, ∑ w499664, (t.table 0 (z (w983067 0)) w951961 w081904 : ℤ) *
    (t.table 1 (z (w983067 1)) w951961 w499664 : ℤ) *
    (t.table 2 (z (w983067 2)) i₂₃ w499664 : ℤ) * (t.table 3 (z (w983067 3)) i₂₃ w081904 : ℤ)

theorem w683730 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) :
    t.v080867 (fun v => z (w983067 v)) = w377055 t z / 2 ^ t.h := by
  simp [w737099.v080867, w377055]

theorem w744481 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) :
    |(w377055 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := v816579.v179275.w833474 t.table fun v => z (w983067 v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |w377055 t z| ≤ _ at h
  calc |(w377055 t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem w508358 (t : w737099 u) : w356815 (fun z => (w377055 t z : ℚ))
    (w372561 w575383 fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine w356815.w570537 w983067
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [w377055, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (w734935 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (w983067 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (w983067 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (w983067 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (w983067 3)) b c : ℤ) : ℚ)).symm

theorem w006048 (z : w651222 → Fin (2 ^ u)) :
    w412903 _ z = w747749 u fun v => z (w983067 v) := by
  unfold w412903 w747749
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, w983067, eq_comm]) rfl rfl

theorem w693975 {T : (w651222 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem w380695 {J C₀ : ℕ} (hu : 2 ≤ u) (w513829 : (J : ℝ) ≤ 2 ^ u)
    (h : w746401 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (t : Fin J → w737099 u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (w377055 (t j) z : ℚ)) ∧
        v265048 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, w512847⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have w641148 : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (w651222 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (w377055 (t j) z : ℚ)
  set Z' := fun z : w651222 → Fin (2 ^ u) => 2 * (Z fun v => z (w983067 v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((w412903 (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (w983067 v)
    have hs : |∑ j, (t j).v080867 x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [w683730, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (w744481 _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).v080867 x := by
      simp [D, x, w683730, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ w747749 u x ∧ (w747749 u x : ℝ) ≤ 1 := by
      unfold w747749; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (w512847 x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', w006048, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, w412903 _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (w693975 fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (w693975 fun z => (key z).1).trans (w641148 2 (by linarith)),
    (w693975 fun z => (key z).2.2).trans (w641148 4 h4)⟩⟩
  · show D + (w412903 _ - D - Z') + Z' = w412903 _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end w080086

end w357961
