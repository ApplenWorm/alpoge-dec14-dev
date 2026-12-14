module

public import P.M35571
public import P.M04763

@[expose] public section

open Finset Filter

namespace w357961

namespace w080086

theorem w734935 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def w377055 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) : ℤ :=
  ∑ w951961, ∑ i₂₃, ∑ w081904, ∑ w499664, (t.table 0 (z (w983067 0)) w951961 w081904 : ℤ) * (t.table 1 (z (w983067 1)) w951961 w499664 : ℤ) *
    (t.table 2 (z (w983067 2)) i₂₃ w499664 : ℤ) * (t.table 3 (z (w983067 3)) i₂₃ w081904 : ℤ)

theorem w683730 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) :
    t.v080867 (fun v => z (w983067 v)) = w377055 t z / 2 ^ t.h := by
  simp [w737099.v080867, w377055]

theorem w744481 (t : w737099 u) (z : w651222 → Fin (2 ^ u)) : |(w377055 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [w377055, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem w508358 (t : w737099 u) : w356815 (fun z => (w377055 t z : ℚ))
    (w372561 w575383 fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine w356815.w570537 w983067 (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [w377055, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (w734935 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem w006048 (z : w651222 → Fin (2 ^ u)) : w412903 _ z = w747749 u fun v => z (w983067 v) := by
  rw [w412903, w747749, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [w983067, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem w693975 {T : (w651222 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem w380695 {J C₀ : ℕ} (hu : 2 ≤ u) (w513829 : (J : ℝ) ≤ 2 ^ u)
    (h : w746401 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (t : Fin J → w737099 u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (w377055 (t j) z : ℚ)) ∧
        v265048 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, w512847⟩ := h
  set D : (w651222 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (w377055 (t j) z : ℚ) with hD
  set Z' : (w651222 → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (w983067 v) with hZ'
  have w675665 : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).v080867 fun v => z (w983067 v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w683730, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have w313712 : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((w412903 (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := w512847 fun v => z (w983067 v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, w675665, hZ', w006048]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have w348618 : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).v080867 fun v => z (w983067 v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [w683730, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (w313712 _)).trans (w744481 _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [w675665, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have w776354 : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (w348618 z)
    have h3 : |(w412903 _ z : ℝ)| ≤ 1 := by
      unfold w412903
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (w313712 _)
    have w911673 : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have w376869 : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, w412903 _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (w693975 hE).trans ?_,
    div_le_self zero_le_one (w313712 _), w313712 _, (w693975 w348618).trans (le_trans (by gcongr; norm_num) w376869),
    (w693975 w776354).trans w376869⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end w080086

end w357961
