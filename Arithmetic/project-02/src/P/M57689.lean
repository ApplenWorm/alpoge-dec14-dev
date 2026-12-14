import P.M51156
import P.M54371
import P.M83746

noncomputable section
namespace w439130.w777336
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333

namespace w029703

theorem w524158 {h : ℕ} (x : ℕ) (hh : 0 < h) : 1 ≤ w719260 h x := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact Nat.one_le_two_pow

theorem w913014 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h1 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 := Real.log_lt_log (by exact_mod_cast hN) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : ((Nat.log 2 N : ℝ) + 1) * Real.log 2 ≤ Nat.log 2 N + 1 :=
    mul_le_of_le_one_right (by positivity) h3.le
  linarith

theorem w289968 {g B S C l : ℕ} (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) :
    g * B + g + (4 * g + 2) * (l + 1) + 1 ≤ S * (C + l + 3) * B := by
  have h1 : (4 * g + 2) * (l + 3) * B ≤ S * (C + l + 3) * B :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hS (by omega))
  have h2 : (4 * g + 2) * (l + 1) ≤ (4 * g + 2) * (l + 1) * B := Nat.le_mul_of_pos_right _ hB
  have h3 : g ≤ g * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem w257610 {B S C l E : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hE : S * (C + l + 3) * B ≤ E) : B + C ≤ E := by
  have h1 : (C + l + 3) * B ≤ S * (C + l + 3) * B := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hS
  have h2 : C ≤ C * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem w633867 {B S C l E : ℕ} (hB : 1 ≤ B) (hE : S * (C + l + 3) * B ≤ E) : S ≤ E := by
  have h1 : S ≤ S * (C + l + 3) := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans ((Nat.le_mul_of_pos_right _ hB).trans hE)

theorem w532753 {m g B S C l E : ℕ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) (hE : S * (C + l + 3) * B ≤ E) :
    m * B ≤ E := by
  have := w289968 (C := C) (l := l) hB hS
  exact (Nat.mul_le_mul_right B hm).trans
    ((Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))).trans (this.trans hE))

theorem w826360 {m g B S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * B ≤ E) (hd : 1 ≤ d) (hL : 0 ≤ L) (w122429 : 0 ≤ ℓ) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (B * (d * (1 + Real.log d) ^ B + L) + d) / d + (4 * g + 2) * ℓ + 1 ≤
      E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have w550553 : B ≤ E := (Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (by omega))).trans hE
  have w372449 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc w550553
  have w722820 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX w722820
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : (m : ℝ) * (B * (d * Y + L) + d) / d = m * B * Y + m * B * (L / d) + m := by
    field_simp
  rw [e1]
  have w359813 : ((g * B + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by exact_mod_cast (w289968 hB hS).trans hE
  have w172686 : ((m * B : ℕ) : ℝ) ≤ E := by exact_mod_cast w532753 hm hB hS hE
  push_cast at w359813 w172686
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have w546845 : 0 ≤ L / d := div_nonneg hL w372449.le
  have a1 : (m : ℝ) * B * Y ≤ g * B * X := by gcongr
  have a2 : (m : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right w172686 w546845
  have hK : (0 : ℝ) ≤ g + (4 * g + 2) * (l + 1) + 1 := by positivity
  have a3 : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ (g + (4 * g + 2) * (l + 1) + 1) * X := by
    have : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
    exact (by linarith : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ g + (4 * g + 2) * (l + 1) + 1).trans
      (le_mul_of_one_le_right hK hX1)
  have w560602 : ((g : ℝ) * B + g + (4 * g + 2) * (l + 1) + 1) * X ≤ E * X :=
    mul_le_mul_of_nonneg_right w359813 (by linarith)
  nlinarith

theorem w740042 {B S C l E d : ℕ} {L ℓ : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hC : 1 ≤ C) (hE : S * (C + l + 3) * B ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) :
    (S : ℝ) * ((B * (d * (1 + Real.log d) ^ B + L) + d) / d + ℓ + 1) ≤ E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : S * B ≤ E := le_trans (by nlinarith [Nat.mul_le_mul_left (S * B) (show 1 ≤ C + l + 3 by omega)]) hE
  have h2 : S * (B + l + 3) ≤ E := by
    have : B + l + 3 ≤ (C + l + 3) * B := by nlinarith
    exact le_trans (by nlinarith [Nat.mul_le_mul_left S this]) hE
  have w550553 : B ≤ E := le_trans (Nat.le_mul_of_pos_left B hS) h1
  have w372449 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc w550553
  have w722820 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX w722820
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : ((B : ℝ) * (d * Y + L) + d) / d = B * Y + B * (L / d) + 1 := by
    field_simp
  rw [e1]
  have w860464 : (S : ℝ) * B ≤ E := by exact_mod_cast h1
  have h2' : (S : ℝ) * (B + l + 3) ≤ E := by exact_mod_cast h2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have w546845 : 0 ≤ L / d := div_nonneg hL w372449.le
  have a1 : (S : ℝ) * B * Y ≤ S * B * X := by gcongr
  have a2 : (S : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right w860464 w546845
  have a3 : (S : ℝ) * (ℓ + 2) ≤ S * (l + 3) * X :=
    (mul_le_mul_of_nonneg_left (by linarith) hS0).trans (le_mul_of_one_le_right (by positivity) hX1)
  have w560602 : (S : ℝ) * (B + l + 3) * X ≤ E * X := mul_le_mul_of_nonneg_right h2' (by linarith)
  nlinarith

theorem w575729 {m g T S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hT : 1 ≤ T) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * T ≤ E) (hd : 1 ≤ d) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (L + T) / d + (4 * g + 2) * ℓ + 1 ≤ m * (L / d) + E := by
  have e1 : (m : ℝ) * (L + T) / d = m * (L / d) + m * T / d := by ring
  rw [e1]
  have h1 : (m : ℝ) * T / d ≤ m * T := div_le_self (by positivity) (by exact_mod_cast hd)
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h2 : (m : ℝ) * T ≤ g * T := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg T)
  have w359813 : ((g * T + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by
    exact_mod_cast (w289968 (C := C) hT hS).trans hE
  push_cast at w359813
  have h3 : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

theorem w456881 {B B' d : ℕ} {L : ℝ} (h : B ≤ B') (hd : 1 ≤ d) (hL : 0 ≤ L) :
    w386415 B d L ≤ w386415 B' d L := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have w372449 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold w386415
  have : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ B' := pow_le_pow_right₀ hc h
  have h0 : (0 : ℝ) ≤ L / d + (1 + Real.log d) ^ B := by positivity
  exact mul_le_mul (by exact_mod_cast h) (by linarith) h0 (Nat.cast_nonneg _)

variable {B S C N E E' : ℕ → ℕ}

theorem w342749 (hB : ∀ g, 1 ≤ B g) (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : w487073 (fun g _ => B g + C g) fun g m d L =>
      m * (B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    w487073 (fun g _ => E g) fun g _ d L => w386415 (E g) d L := by
  intro g P T m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T m k r f p q hF hD hP hq F y hy).imp (w439130.w056610.w637777.w211533
    (w257610 (hB g) (by have := hS g; omega) (hE g))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact w826360 (by have := hF.2.1; omega) (hB g) (hS g) (hE g) Module.finrank_pos (w010690.w564298 F)
    (Real.log_natCast_nonneg _) (w913014 _)

theorem v551462 {Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop} (hB : ∀ g, 1 ≤ B g) (hC : ∀ g, 1 ≤ C g)
    (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : w375652 Q S (fun g _ => B g + C g) fun g d L =>
      S g * ((B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + Real.log (N g) + 1)) :
    w375652 Q E (fun g _ => E g) fun g d L => w386415 (E g) d L := by
  intro g P T m f hF hQ hI F _ _ y hy
  have hS₁ : 1 ≤ S g := by have := hS g; omega
  refine (h g P T m f hF hQ hI F y hy).imp (w439130.w056610.w637777.w211533 (w257610 (hB g) hS₁ (hE g)))
    fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w633867 (hB g) (hE g))) (w010690.w337037 P y)
  · exact w740042 (hB g) hS₁ (hC g) (hE g) Module.finrank_pos (w010690.w564298 F)
      (w913014 _)

theorem w419554 (hE : ∀ g, E g ≤ E' g) (h : w670783 (fun g _ => E g) fun g d L => w386415 (E g) d L) :
    w670783 (fun g _ => E' g) fun g d L => w386415 (E' g) d L := by
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 w911673 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 w911673 F x hx hxb).imp (w439130.w056610.w637777.w211533 (hE g))
    fun hH => hH.trans (w456881 (hE g) Module.finrank_pos (w010690.w564298 F))

theorem w771921 {T : ℕ → ℕ → ℕ} (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : w487073 (fun g d => T g d + C g) fun g m d L => m * (L + T g d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    w534333.w622430 E := by
  intro g P T' m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T' m k r f p q hF hD hP hq F y hy).imp (w439130.w056610.w637777.w211533
    (w257610 (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact w575729 (by have := hF.2.1; omega) (hT g _) (hS g) (hE g _) Module.finrank_pos (w913014 _)

end w029703

open w029703 in
theorem w760079 : w777336.w029703 := by
  intro hT
  have hB : ∀ g, 1 ≤ w524489 g := fun g => by unfold w524489; exact w524158 _ (by norm_num)
  have hC : ∀ L, 1 ≤ size L := fun L => by unfold size; exact Nat.one_le_two_pow
  unfold w989021 w822014 w564861
  dsimp only
  exact ⟨w342749 (S := fun g => size (depth g)) (C := fun g => size (v655071 g + 1)) (N := fun g => w381047 g) hB
      (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    v551462 (S := fun g => size (depth g)) (C := fun g => size (v655071 g + 1)) (N := fun g => w381047 g) hB
      (fun _ => hC _) (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    w419554 (E := fun g => w502590 ((g + 2) ^ 2)) fun g => (hT g 0).2.2.2⟩

end w439130.w777336
