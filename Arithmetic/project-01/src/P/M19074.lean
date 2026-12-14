import P.M66215
import P.M83496
import P.M97130
import P.M17582
import P.M65570
import P.M50379

set_option autoImplicit false

noncomputable section
namespace w810138.w052580
open w439130.w611278 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem w611300 {N : ℕ} (hN : 0 < N) (d : ℤ) :
    ∑ b : Fin N, exp (2 * Real.pi * I * ((d : ℂ) * ((b : ℕ) : ℂ) / N)) = if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp : ∀ b : ℕ, exp (2 * Real.pi * I * ((d : ℂ) * (b : ℂ) / N)) = exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ b := by
    intro b
    rw [← exp_nat_mul]; congr 1; ring
  simp only [hp]
  rw [Fin.sum_univ_eq_sum_range (fun b => exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ b) N]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    have : exp (2 * Real.pi * I * ((((N : ℤ) * e : ℤ) : ℂ) / N)) = 1 := by
      rw [exp_eq_one_iff]; exact ⟨e, by push_cast; field_simp⟩
    rw [this]; simp
  · have h1 : exp (2 * Real.pi * I * ((d : ℂ) / N)) ≠ 1 := by
      rw [Ne, exp_eq_one_iff]
      rintro ⟨e, he⟩
      refine h ⟨e, ?_⟩
      have h2 : (d : ℂ) / N = e := mul_left_cancel₀ two_pi_I_ne_zero (by rw [he]; ring)
      have h3 : (d : ℂ) = N * e := by rw [← h2]; field_simp
      exact_mod_cast h3
    have h2 : exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ N = 1 := by
      rw [← exp_nat_mul, exp_eq_one_iff]; exact ⟨d, by field_simp⟩
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

def v208099 (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (w935068 g N) ℂ, P.IsHomogeneous k ∧
    ∀ w, F w = eval (w352600 N τ ((N : ℂ) • w)) P

theorem w075794 {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {S : Set ((Fin g → ℂ) → ℂ)}
    (hS : ∀ F ∈ S, v208099 N k τ F) {F : (Fin g → ℂ) → ℂ} (hF : F ∈ Submodule.span ℂ S) : v208099 N k τ F := by
  induction hF using Submodule.span_induction with
  | mem F h => exact hS F h
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, fun w => by simp⟩
  | add F G _ _ h h' =>
    obtain ⟨P, hP, e⟩ := h
    obtain ⟨Q, hQ, e'⟩ := h'
    exact ⟨P + Q, hP.add hQ, fun w => by simp [e, e']⟩
  | smul c F _ h =>
    obtain ⟨P, hP, e⟩ := h
    exact ⟨C c * P, hP.C_mul c, fun w => by simp [e]⟩

theorem w435486 {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (u : Fin g → ℤ) :
    v208099 N 1 τ (w330729 (N ^ 2) τ u) := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
  let a : Fin g → Fin N := fun j => ⟨(u j % N).toNat, by
    have := Int.emod_lt_of_pos (u j) w990699
    have := Int.emod_nonneg (u j) w990699.ne'
    omega⟩
  let r : Fin g → ℤ := fun j => u j / N
  have hu : ∀ j, (u j : ℂ) = N * r j + ((a j : ℕ) : ℂ) := by
    intro j
    have h1 : ((a j : ℕ) : ℤ) = u j % N := Int.toNat_of_nonneg (Int.emod_nonneg (u j) w990699.ne')
    have h2 : u j = N * r j + ((a j : ℕ) : ℤ) := by rw [h1]; exact (Int.mul_ediv_add_emod _ _).symm
    exact_mod_cast h2
  let lam : (Fin g → Fin N) → ℂ := fun b => ((N : ℂ) ^ g)⁻¹ *
    exp (-(2 * Real.pi * I * ∑ j, ((r j : ℂ) + ((a j : ℕ) : ℂ) / N) * (((b j : ℕ) : ℂ) / N)))
  refine ⟨∑ b, C (lam b) * X (a, b), IsHomogeneous.sum _ _ _ fun b _ => (isHomogeneous_X ℂ _).C_mul _, fun w => ?_⟩
  let v : (Fin g → ℤ) → Fin g → ℂ := fun m j => m j + ((a j : ℕ) : ℂ) / N
  let T : (Fin g → ℤ) → ℂ := fun m =>
    exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) + 2 * Real.pi * I * (v m ⬝ᵥ (N : ℂ) • w))
  let χ : (Fin g → Fin N) → (Fin g → ℤ) → ℂ := fun b m =>
    ∏ j, exp (2 * Real.pi * I * (((m j - r j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / N))
  have w220495 : ∀ b m, lam b * exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) +
      2 * Real.pi * I * (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)) =
      ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) := by
    intro b m
    simp only [lam, T, χ]
    rw [← exp_sum, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    have : (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N) = v m ⬝ᵥ (N : ℂ) • w +
        (∑ j, ((r j : ℂ) + ((a j : ℕ) : ℂ) / N) * (((b j : ℕ) : ℂ) / N) +
          ∑ j, ((m j - r j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / N) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, v]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [this, ← Finset.mul_sum]; ring
  have hsum : ∀ b : Fin g → Fin N, Summable fun m => exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) +
      2 * Real.pi * I * (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)) := by
    intro b
    have := (w153136 0 hτ (fun j => ((a j : ℕ) : ℝ) / N)
      (fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)).of_norm
    refine this.congr fun m => ?_
    simp [w223043, w745677, v]
  have h1 : eval (w352600 N τ ((N : ℂ) • w)) (∑ b, C (lam b) * X (a, b)) =
      ∑' m, ∑ b : Fin g → Fin N, ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) := by
    rw [Summable.tsum_finsetSum fun b _ => ((hsum b).mul_left (lam b)).congr (w220495 b), map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval_C, eval_X, ← tsum_congr (w220495 b), tsum_mul_left]
    rfl
  have h2 : ∀ m, ∑ b : Fin g → Fin N, ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) =
      if ∀ j, (N : ℤ) ∣ m j - r j then T m else 0 := by
    intro m
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ b : Fin g → Fin N, χ b m = ∏ j, if (N : ℤ) ∣ m j - r j then (N : ℂ) else 0 := by
      simp only [← w611300 hN]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [this]
    split_ifs with h
    · simp only [h, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
      simp
  have hinj : Function.Injective fun (n : Fin g → ℤ) j => (N : ℤ) * n j + r j := fun n n' h =>
    funext fun j => mul_left_cancel₀ w990699.ne' (add_right_cancel (congrFun h j))
  rw [h1, tsum_congr h2, ← hinj.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [if_pos fun j => ⟨n j, by ring⟩]
    have w573381 : v (fun j => (N : ℤ) * n j + r j) = (N : ℂ) • fun j => (n j : ℂ) + (u j : ℂ) / ((N ^ 2 : ℕ) : ℂ) := by
      ext j
      simp only [v, Pi.smul_apply, smul_eq_mul, hu j]
      push_cast; field_simp; ring
    simp only [T, w573381, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1
    push_cast; ring
  · intro m hm
    have hm' : ∀ j, (N : ℤ) ∣ m j - r j := by
      by_contra hc
      exact hm (if_neg hc)
    choose n hn using hm'
    exact ⟨n, funext fun j => by have := hn j; show (N : ℤ) * n j + r j = m j; linarith⟩

theorem w408342 (g : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ k : ℕ,
    ∀ F, w182735 ((k + 1) * (2 * n) ^ 2) τ F → v208099 (2 * n) (k + 1) τ F := by
  obtain ⟨N₀, h⟩ := w277337 g
  refine ⟨N₀ + 1, Nat.succ_pos _, fun τ hτ => ?_⟩
  have hle : N₀ ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, w182735 ((2 * (N₀ + 1)) ^ 2) τ F → v208099 (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    w075794 (by rintro _ ⟨u, rfl⟩; exact w435486 (by omega) hτ u)
      (w847109 g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine w075794 ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem w463226 {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ)
    (m : Fin g → ℤ) (c : w935068 g N) :
    w304546 N τ (z + (2 * N : ℂ) • w905737 m) c = w304546 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := w925158 g N τ z 0 (fun j => 2 * N * m j) c hτ
  have e : w778996 τ 0 (fun j => 2 * N * m j) = (2 * N : ℂ) • w905737 m := by
    ext j; simp [w778996, w905737, mulVec, dotProduct]
  rw [e] at h
  rw [h, (exp_eq_one_iff.2 ⟨∑ j, ((c.1 j : ℕ) : ℤ) * (2 * m j), ?_⟩ : exp _ = 1), one_mul]
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero,
    sub_zero, zero_add]
  push_cast
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem w450118 {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ)
    (m : Fin g → ℤ) (c : w935068 g N) :
    w304546 N τ (z + (2 * N : ℂ) • τ *ᵥ w905737 m) c =
      exp (-(Real.pi * I * (2 * N) ^ 2 * (w905737 m ⬝ᵥ τ *ᵥ w905737 m)) -
        2 * Real.pi * I * (2 * N) * (w905737 m ⬝ᵥ z)) * w304546 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := w925158 g N τ z (fun j => 2 * N * m j) 0 c hτ
  have e0 : (fun j => (((fun j => 2 * (N : ℤ) * m j) j : ℤ) : ℂ)) = (2 * N : ℂ) • w905737 m := by
    ext j; simp [w905737]
  have e : w778996 τ (fun j => 2 * N * m j) 0 = (2 * N : ℂ) • τ *ᵥ w905737 m := by
    rw [w778996, e0, mulVec_smul]
    ext j; simp
  rw [e, e0] at h
  rw [h]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, 2 * m j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have e2 : ((2 * N : ℂ) • w905737 m ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      2 * N * (w905737 m ⬝ᵥ z) + ∑ j, 2 * (m j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, w905737, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have w694113 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
    simp [dotProduct]
  rw [e2, w694113, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  push_cast; ring

theorem w287428 (g : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    v818778.w889322 (w352600 (2 * n) τ) := by
  obtain ⟨n, hn, h⟩ := w408342 g
  refine ⟨n, hn, fun τ hτ => ?_⟩
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => w250189 g (2 * n) τ c hτ
  refine ⟨?_, fun z s v w573381 => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := w049857 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : w574215 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, w730529, w352600] using this
  · have hl := Fintype.linearIndependent_iff.1 (w439130.w611278.w949397.w574557 g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← w573381]
        congr 1
        ext c
        have e1 : fderiv ℂ (w352600 (2 * n) τ) z v c =
            fderiv ℂ (fun w => w304546 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => w304546 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] w935068 g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => w304546 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        w304546 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, w463226 hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, w450118 hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

end w810138.w052580
