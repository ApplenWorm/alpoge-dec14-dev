import P.M15830

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g r M : ℕ}

def w283547 {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def v407895 (x y : w613553 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def w438876 (x y : w613553 g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def w524161 (l : w613553 g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def w899098 (c : w529675 g M) : w613553 g → ℤ := fun i => (c i : ℕ)
def w569478 (o : w570889 r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem w857384 (o : w570889 r) : w827376 (v821038 o) = w283547 (w569478 o) := by
  funext j
  rcases o with _ | p
  · simp [w827376, v821038, w283547, w569478]
  · simp only [w827376, v821038, w283547, w569478, Option.elim]; split_ifs <;> simp

theorem w471976 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    w283547 (A *ᵥ v) = w343542 (A.map Int.cast) *ᵥ w283547 v := by
  ext i; simp [mulVec, dotProduct, w283547, w343542]

theorem w086295 {κ : Type} (a b : κ → ℤ) : w283547 (a + b) = w283547 a + w283547 b := funext fun i => by simp [w283547]
theorem w692385 {κ : Type} (k : ℤ) (a : κ → ℤ) : w283547 (k • a) = (k : ℝ) • w283547 a := funext fun i => by simp [w283547]

theorem w646786 (a b : w613553 g → ℤ) : v407895 (w283547 a) (w283547 b) = w438876 a b := by
  simp [v407895, w438876, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, w283547]

theorem w912558 (x y z : w613553 g → ℝ) : v407895 (x + y) z = v407895 x z + v407895 y z := add_dotProduct _ _ _
theorem w348127 (x y z : w613553 g → ℝ) : v407895 x (y + z) = v407895 x y + v407895 x z := by rw [v407895, mulVec_add, dotProduct_add]; rfl
theorem w497913 (t : ℝ) (x y : w613553 g → ℝ) : v407895 (t • x) y = t * v407895 x y := smul_dotProduct _ _ _
theorem w591342 (t : ℝ) (x y : w613553 g → ℝ) : v407895 x (t • y) = t * v407895 x y := by rw [v407895, mulVec_smul, dotProduct_smul]; rfl
theorem w615371 (x y : w613553 g → ℝ) : v407895 x y = -v407895 y x := w689224 x y

theorem w963437 (γ : w467740 g) (x y : w613553 g → ℝ) : v407895 (toR (v886128 γ.1) *ᵥ x) (toR (v886128 γ.1) *ᵥ y) = v407895 x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := w994896.w879750
  have e2 : toR (v886128 γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, v886128]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [v407895, v407895, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem w582790 (τ : w300491 g) (y : w613553 g → ℝ) (l : w613553 g → ℤ) :
    w309952 τ (y + w283547 l) = ex ((w524161 l + (v407895 (w283547 l) y : ℂ)) / 2) * w309952 τ y := by
  have e : (fun i => (((y + w283547 l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + w994896.w684624 l := by
    funext i; simp [w283547, w994896.w684624]
  have e1 : v452230 (w283547 l) = w994896.w684624 l ∘ .inl := by funext i; simp [v452230, w283547, w994896.w684624]
  have e2 : v799816 (w283547 l) = w994896.w684624 l ∘ .inr := by funext i; simp [v799816, w283547, w994896.w684624]
  rw [w814843, w814843, e, w994896.w177974, w994896.w344779, w994896.w951634, w994896.w825177, ← w958366, v407895, w846634, e1, e2, ← add_div]
  rfl

theorem v617223 (τ : w300491 g) (x y : w613553 g → ℝ) : v269580 τ x y = ex (-(v407895 x y : ℂ) / 2) * w309952 τ (x + y) := rfl

theorem w552510 (τ : w300491 g) (x y : w613553 g → ℝ) (l : w613553 g → ℤ) :
    v269580 τ (x + w283547 l) y = ex ((w524161 l + (v407895 (w283547 l) x : ℂ)) / 2) * v269580 τ x y := by
  rw [v617223, v617223, add_right_comm, w582790, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366, w912558, w348127]
  congr 2; push_cast; ring

theorem w872605 (τ : w300491 g) (x y : w613553 g → ℝ) (l : w613553 g → ℤ) :
    v269580 τ x (y + w283547 l) = ex ((w524161 l + (v407895 (w283547 l) y : ℂ)) / 2 + v407895 (w283547 l) x) * v269580 τ x y := by
  rw [v617223, v617223, ← add_assoc, w582790, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366, w348127, w348127,
    w615371 x (w283547 l)]
  congr 2; push_cast; ring

theorem w741411 (τ : w300491 g) (y : w613553 g → ℝ) (c : w529675 g M) : v892529 M τ y c = v269580 τ ((M : ℝ)⁻¹ • w283547 (w899098 c)) y := by
  rw [v892529]; congr 1; funext i; simp [w283547, w899098, div_eq_inv_mul]

theorem v544306 (τ : w300491 g) (y : w613553 g → ℝ) (l : w613553 g → ℤ) (c : w529675 g M) : v892529 M τ (y + w283547 l) c =
    ex ((w524161 l + (v407895 (w283547 l) y : ℂ)) / 2 + (w438876 l (w899098 c) : ℂ) / M) * v892529 M τ y c := by
  rw [w741411, w741411, w872605, w591342, w646786]
  congr 2; push_cast; ring

theorem w863110 {γ : w467740 g} {τ τ' : w300491 g} {s : ℂ} {h : w613553 g → ℝ}
    (H : ∀ y, w309952 τ' (toR (v886128 γ.1) *ᵥ y) = s * v269580 τ h y) (x y : w613553 g → ℝ) :
    v269580 τ' (toR (v886128 γ.1) *ᵥ x) (toR (v886128 γ.1) *ᵥ y) = s * ex (-(v407895 h x : ℂ) / 2) * v269580 τ (h + x) y := by
  rw [v617223, w963437, ← mulVec_add, H, v617223, v617223, add_assoc, w348127, w912558, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← w958366, ← w958366]
  congr 3; push_cast; ring

theorem w463359 (hM : 0 < M) (a : w613553 g → ℤ) : ∃ (c : w529675 g M) (l : w613553 g → ℤ), a = w899098 c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem w329892 (hM : 0 < M) (a l : w613553 g → ℤ) : (M : ℝ)⁻¹ • w283547 (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • w283547 a + w283547 l := by
  rw [w086295, w692385, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem w821571 (hL : w874812) (hM : 0 < M) (h2 : 2 ∣ M) (γ : w467740 g) : ∃ (π : w529675 g M ≃ w529675 g M) (n : w529675 g M → ℤ),
    ∀ τ ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      v892529 M (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * v892529 M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have w384687 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : w529675 g M => w463359 hM (γ.1 *ᵥ (w899098 c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (w899098 c - w899098 c') = (M : ℤ) • (l c - l c') := by
      rw [show w899098 c - w899098 c' = w899098 c + (-k : ℤ) • e - (w899098 c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -w438876 e (w899098 c + (-k : ℤ) • e) - 2 * M * w524161 (l c) - 2 * w438876 (l c) (w899098 (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have w766643 : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • w283547 e := funext fun i => by simp [w283547, div_eq_inv_mul]
  have h1 := w863110 H ((M : ℝ)⁻¹ • w283547 (w899098 c + (-k : ℤ) • e)) y
  have w694113 : (2 : ℝ)⁻¹ • w283547 e + (M : ℝ)⁻¹ • w283547 (w899098 c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • w283547 (w899098 c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [w283547, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (v886128 γ.1) *ᵥ w283547 _ = _ from (w471976 γ.1 _).symm, w766643, w694113, w497913, w591342, w646786, hπ,
    w329892 hM, w552510, w591342, w646786, ← w741411, ← w741411] at h1
  have w456038 : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, w958366]; ring
  refine mul_left_cancel₀ (w714227 _) (h1.trans (w456038 _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem w071638 (hL : w874812) (hF : w811979) (hM : 0 < M) (h4 : 4 ∣ M) {γ : w467740 g} (hc : w217070 (2 * M) γ.1 1) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) {κ : ℂ} (hκ : w814753 M (v089970 γ.1 τ) = κ • w814753 M τ) (y : w613553 g → ℝ) :
    v892529 M (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ y) = κ • v892529 M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((w438876 (B *ᵥ a) a : ℂ) / M) * v269580 (v089970 γ.1 τ) ((M : ℝ)⁻¹ • w283547 a) (toR (v886128 γ.1) *ᵥ w) =
      s * v269580 τ ((M : ℝ)⁻¹ • w283547 a) w := fun a w => by
    have h1 := w863110 H ((M : ℝ)⁻¹ • w283547 a) w
    have e0 : (fun i => (((0 : w613553 g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : w524161 ((2 : ℤ) • B *ᵥ a) = 4 * w524161 (B *ᵥ a) := by
      simp only [w524161, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (v886128 γ.1) *ᵥ w283547 _ = _ from (w471976 γ.1 _).symm, hγ, w329892 hM, w552510, e0,
      zero_add, show v407895 0 ((M : ℝ)⁻¹ • w283547 a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, w287139,
      mul_one, e1, w692385, w497913, w591342, w646786] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← w158689 (2 * w524161 (B *ᵥ a)), ← w958366]
    congr 2
    push_cast; field_simp; ring
  have w264725 : ∀ a, v269580 (v089970 γ.1 τ) ((M : ℝ)⁻¹ • w283547 a) 0 = κ * v269580 τ ((M : ℝ)⁻¹ • w283547 a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := w463359 hM a
    rw [w329892 hM, w552510, w552510, ← w741411, ← w741411, w682366, w682366, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((w438876 (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • w283547 a))
    have w713276 : v269580 τ ((M : ℝ)⁻¹ • w283547 (a + (2 * k : ℤ) • w899098 c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • w283547 (a + (2 * k : ℤ) • w899098 c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • w283547 (w899098 c) + (M : ℝ)⁻¹ • w283547 a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [w283547, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(w899098 c i : ℝ) * this
      rw [w741411, v617223] at hc
      rw [v617223, e2]
      exact mul_ne_zero (w714227 _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • w899098 c) 0
    rw [mulVec_zero, w264725, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ w713276 h1]
    have h2 := w963437 γ (w283547 a) (w283547 (w899098 c))
    rw [show toR (v886128 γ.1) *ᵥ w283547 a = _ from (w471976 γ.1 _).symm,
      show toR (v886128 γ.1) *ᵥ w283547 (w899098 c) = _ from (w471976 γ.1 _).symm, hγ, hγ] at h2
    have h3 := (w646786 (B *ᵥ (a + (2 * k : ℤ) • w899098 c)) (a + (2 * k : ℤ) • w899098 c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [w086295, w692385, w912558, w348127, w497913, w591342, w615371 (w283547 a) (w283547 (B *ᵥ w899098 c))] at h2 h3
    simp only [w646786] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have w911673 : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← w158689 (w438876 (B *ᵥ w899098 c) a - M * w438876 (B *ᵥ a) (B *ᵥ w899098 c) + k * w438876 (B *ᵥ w899098 c) (w899098 c)), ← w958366]
    congr 2
    push_cast; field_simp
    rw [w911673] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (w899098 c) y
  rw [← hq (w899098 c), mul_assoc, ← w741411, ← w741411] at h1
  exact mul_left_cancel₀ (w714227 _) h1

end w228282.B
