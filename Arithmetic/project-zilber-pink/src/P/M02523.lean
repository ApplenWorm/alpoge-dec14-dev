import P.M84734

set_option autoImplicit false

noncomputable section
namespace w810138.w557246
open Matrix w810138.w527224
variable {g : ℕ}

lemma w720466 {l : ℤ} {d : v574918 g} (H : ∀ n, l ∣ v657442 n d) (i : w613553 g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [v657442, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [v657442, J, fromBlocks_mulVec, neg_mulVec] using this
lemma w343131 {N : ℕ} {A B : v460876 g ℤ} : w217070 N A B ↔ ∃ C : v460876 g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : v574918 g → F}

def W (ζ : ℤ → F) (u : v574918 g → F) (x c : v574918 g) : F := ζ (v657442 x c) * u (c + x)
def w682678 (l : ℤ) (ζ : ℤ → F) (u : v574918 g → F) (x x' : v574918 g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma w888614 (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) (x : v574918 g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (w153704 S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma w682678.v419109 (x : v574918 g) : w682678 l ζ u x x 1 := fun _ => (one_mul _).symm
lemma w682678.trans {x y z : v574918 g} {α β : F} (h1 : w682678 l ζ u x y α) (h2 : w682678 l ζ u y z β) :
    w682678 l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma w682678.v584265 (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) {x y : v574918 g} {α β : F} (h1 : w682678 l ζ u x y α)
    (h2 : w682678 l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := w888614 S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma w682678.v164908 (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) {x y : v574918 g} {α : F} (h1 : w682678 l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := w888614 S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma w424738 (S : w911996 (2 * l) ζ u) (x y a b c s : v574918 g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : w613553 g → Fin 2, ζ (16 * l ^ 2 * S.w404077.choose m - 4 * l ^ 2 * v657442 s (v229546 m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • v229546 m)) * W ζ u y (l • (s - b - (2 : ℤ) • v229546 m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • v229546 m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • v229546 m))) := by
  have R := S.w404077.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (v657442 (x + y) (l • a)) * ζ (v657442 (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • v229546 m = l • (a - s + (2 : ℤ) • v229546 m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • v229546 m = -(l • (s - b - (2 : ℤ) • v229546 m) + y) := by module
  have w694113 : l • c + (-(l • s) - x) + (2 * l) • v229546 m = -(l • (s - c - (2 : ℤ) • v229546 m) + x) := by module
  have w033666 : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • v229546 m =
    -(l • (a + b + c - s - (2 : ℤ) • v229546 m) + x) := by module
  rw [e1, e2, w694113, w033666, S.even, S.even, S.even]
  have z : ζ (v657442 (x + y) (l • a)) * ζ (v657442 (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.w404077.choose m + 2 * (2 * l) * v657442 (-(l • s) - x) (v229546 m)) =
      ζ (16 * l ^ 2 * S.w404077.choose m - 4 * l ^ 2 * v657442 s (v229546 m)) * ζ (v657442 y (l • (a - s + (2 : ℤ) • v229546 m))) *
        ζ (v657442 y (l • (s - b - (2 : ℤ) • v229546 m))) * ζ (v657442 x (l • (s - c - (2 : ℤ) • v229546 m))) *
          ζ (v657442 x (l • (a + b + c - s - (2 : ℤ) • v229546 m))) := by
    simp only [← S.w647501]; congr 1
    simp only [w549792, w142327, w196417, w792386, w544189, w404260, w732171]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • v229546 m) + y) * u (l • (s - b - (2 : ℤ) • v229546 m) + y) *
    u (l • (s - c - (2 : ℤ) • v229546 m) + x) * u (l • (a + b + c - s - (2 : ℤ) • v229546 m) + x)) * z

lemma w682678.add (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : v574918 g} {α β : F}
    (hx : w682678 l ζ u x x' α) (hy : w682678 l ζ u y y' β) (a b : v574918 g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : v574918 g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := w424738 S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (w424738 S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma w032910 (S : w911996 (2 * l) ζ u) (x n : v574918 g) : w682678 l ζ u (x + (16 * l) • n) x (ζ (16 * l * v657442 n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, w911126 S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.w647501, ← S.w647501]
  congr 1
  refine w889756 S (v657442 n c) ?_
  simp only [w549792, w142327, w404260, w732171]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : w911996 (2 * L) ζ u) (H : w070671 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : v785893 L ζ)
    {x x' : v574918 g} {κ : F} (hx : w682678 L ζ u x x' κ) (i : w613553 g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨w525533, h1⟩ : ∃ w525533, w682678 L ζ u d 0 w525533 := by
    obtain ⟨a, ha⟩ := w888614 S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (w682678.v419109 x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, w682678 L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := w888614 S H (y - d)
    refine ⟨w525533 ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (w682678.v419109 y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have w310890 : μ 0 ≠ 0 := (hμ 0).v164908 S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := w888614 S H (y + z)
    obtain ⟨b, hb⟩ := w888614 S H (y - z)
    have := (hμ y).add S H h2 (w682678.v419109 z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : v574918 g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have w066881 := pow_ne_zero 2 w310890
  have w033848 : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have w087246 := q a a
    have w105579 := q b b
    have w358612 := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at w087246 w105579
    rw [e1, e2, hχ] at w358612
    refine mul_left_cancel₀ (mul_ne_zero w066881 w066881) ?_
    linear_combination (-(μ 0 ^ 2)) * w358612 + (μ (b + b) * μ 0) * w087246 + (μ 0 ^ 2 * χ a) * w105579
  have w013014 : χ 0 = 1 := mul_left_cancel₀ w066881 (by rw [mul_one]; exact (hχ 0).symm)
  have w702069 : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [w013014]
    | succ j ih => rw [pow_succ, ← ih, ← w033848]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : v574918 g → F, ∀ y, w682678 L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using w682678.v419109 y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, w033848, w033848, w013014]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have w845176 : ∀ y, ν y = ζ (16 * L * v657442 d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.v584265 S H (w032910 S y d)
  refine w720466 (fun n => ?_) i
  have a1 := (hν n).2
  rw [w845176, w845176, ← w702069, cast, w114438, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * v657442 n d) * μ 0 := by
    have p1 := w032910 S 0 n
    rw [zero_add, w114438, mul_zero, S.z0] at p1
    have p2 := w032910 S d n
    have w042049 := hμ 0
    rw [zero_add] at w042049
    rw [add_comm] at p2
    exact ((hμ _).trans p1).v584265 S H (p2.trans w042049)
  have a3 : ζ (16 * L * v657442 n d) ^ 2 = ζ (16 * L * v657442 d n) ^ 2 := by
    refine mul_left_cancel₀ w066881 ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have w560602 : ζ (32 * L * (2 * v657442 n d)) = 1 := by
    have e : (32 * L * (2 * v657442 n d) : ℤ) = (4 : ℕ) * (16 * L * v657442 n d) := by push_cast; ring
    have z := w460357 S (16 * L * v657442 n d)
    rw [← mul_neg, ← w640286] at z
    rw [e, w348825 S]
    calc _ = ζ (16 * L * v657442 n d) ^ 2 * ζ (16 * L * v657442 n d) ^ 2 := by ring
      _ = (ζ (16 * L * v657442 n d) * ζ (16 * L * v657442 d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ w560602)

lemma w755438 (L : ℕ) (hL : Odd L) (S : w911996 (2 * L) ζ u) (H : w070671 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : v785893 L ζ)
    {A B : v460876 g ℤ} (hA : w217070 32 A 1) (hB : w217070 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    w217070 L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : v460876 g ℤ}, w217070 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := w343131.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, w911126 S, W]
    congr 1
    refine w889756 S (L * v657442 x c - L * v657442 (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [w549792, w142327, w404260, w732171, w940453, w640286 x c]
    linear_combination (-(32 * L * v657442 x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have w238667 : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact w238667.dvd_of_dvd_mul_left this
end inj

end w810138.w557246
