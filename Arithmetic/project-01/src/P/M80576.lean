import P.M55893
import P.M99654

namespace w595962

open w242173.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem w982104 (hM : w493923 g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold w493923 at hM
  nlinarith

private theorem w793561 (hM : w493923 g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast w982104 hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem w065470 (hM : w493923 g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast w982104 hM
  have := w793561 hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem w044621 (h : Ω.IsSymm) (a : V (Fin g)) : (v902823 Ω a fun _ => 1) = w385834 Ω a :=
  (w498997 a none).symm.trans (w722466 h a)

private theorem v354052.w234297 (h : v354052 Ω) (hM : w493923 g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : w668776 p)
    {c : ℂ} (k : ∀ b : w529675 (Fin g) M, v902823 Ω (v749107 b) p = c * v902823 Ω (v749107 b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have w743280 := w982104 hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := w484776 (N := M) (by omega) (0 : V (Fin g)) m
  have one : w668776 fun _ : Fin g → ℝ => 1 := w751397 none
  have e₁ := hu Ω _ p h.v834982 hp
  have e₂ := hu Ω _ _ h.v834982 one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have w573381 (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.w930849 hM w573381 hp 0
  have b₂ := h.w930849 hM w573381 one 0
  have e : w233411 M Ω 0 (fun i => m i / M) p = c * w233411 M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have w400965 : 0 < ‖w210963 Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (w384488 _)
  rw [e] at b₁
  generalize w233411 M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (w210963 Ω 0 fun i => m i / M) = G at b₁ b₂ w400965
  refine le_of_mul_le_mul_right ?_ w400965
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem v354052.v649053 (h : v354052 Ω) (hM : w493923 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : w529675 (Fin g) M,
      v902823 Ω (v749107 b) (fun x => w040329 x ⬝ᵥ D *ᵥ w040329 x) = c * v902823 Ω (v749107 b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := w982104 hM; omega]
  have hδ := w065470 hM
  have w472162 := w793561 hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.w234297 hM (w999173 d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ w472162 δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [w040329, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : w040329 (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [w040329, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem v354052.w801792 (h : v354052 Ω) (hM : w493923 g ≤ M) :
    ∃ b : w529675 (Fin g) M, 1 / 2 ≤ ‖w385834 Ω (v749107 b)‖ := by
  by_contra! n
  have w743280 := w982104 hM
  obtain ⟨u, u1, hu⟩ := w484776 (N := M) (by omega) (0 : V (Fin g)) 0
  have one : w668776 fun _ : Fin g → ℝ => 1 := w751397 none
  have e := hu Ω _ _ h.v834982 one
  have b := h.w930849 hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : w210963 Ω 0 (fun _ => 0) = 1 := by simp [w210963, w040329, dotProduct, w340790]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, w044621 h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * w385834 Ω (v749107 b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * w385834 Ω (v749107 b))
  rw [norm_one, norm_sub_rev] at t
  linarith [w065470 hM]

theorem v354052.w778082 (h : v354052 Ω) (hM : w493923 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : w529675 (Fin g) M,
      v902823 Ω (v749107 b) (fun x => w040329 x ⬝ᵥ D *ᵥ w040329 x) = c * v902823 Ω (v749107 b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, w382937⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have w575353 : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (w382937 (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.v649053 hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ w575353]; exact w382937 (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [w669498, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ w575353.ne'] at this
  exact this.false

theorem v354052.w752385 (h : v354052 Ω) (hM : w493923 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : w529675 (Fin g) M, HasDerivAt (fun t : ℂ => w385834 (Ω + t • D) (v749107 b)) (c * w385834 Ω (v749107 b)) 0) : D = 0 := by
  have w837908 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.w778082 hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := w714963 h.w499241.2 D (v749107 b)
  simp only [fun t : ℂ => w722466 (h.symm.add (hD.smul t)) (v749107 b)] at d
  have e (l : Fin g → ℤ) : (w040329 fun i => (l i : ℝ) + (v749107 b).1 i) = w356441 (v749107 b) l := by
    funext i
    simp [w040329, w356441]
  rw [w044621 h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ w837908, w669498]
  simp only [e]

end w595962
