import P.M19542
import P.M20730
import P.M71871
import P.M92506

set_option autoImplicit false
noncomputable section
namespace w872523.P.w515290
open Matrix w123946 w242173.K w892023
open w810138 (w613553 w180751 w499241)
open w217432 (w340002)
variable {h : ℕ}

def co : (w613553 h → ℚ) ≃ₗ[ℚ] w811617 (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem w955636 (y : w613553 h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem w648181 {y : w613553 h → ℚ} : co y ∈ w829584 (Fin h) ↔ ∃ m : w613553 h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [w829584, AddSubgroup.mem_prod, w955636, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem w640626 (x y : w613553 h → ℚ) : w419095 (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [w419095, w955636, J, dotProduct, mulVec, one_apply]
theorem w105844 (W : w810138.w300491 h) (y : w613553 h → ℚ) : w443008 W (v382633 (co y)) = w810138.w805591 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [w443008, v382633, w955636, w810138.w805591, w242173.K.w040329, mulVec, dotProduct, one_apply, add_comm]
theorem w451083 (z : ℂ) : w810138.ex z = w242173.K.ex (2 * z) := by rw [w810138.ex, w242173.K.ex]; congr 1; ring
theorem w881340 {W : w810138.w300491 h} (s : W.IsSymm) (y : w613553 h → ℚ) : w810138.w456816 W y = w385834 W (v382633 (co y)) := by
  rw [w810138.w456816, w385834, v384309, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : w242173.K.w040329 (v382633 (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [w242173.K.w040329, v382633, w955636]
  have e₂ : w242173.K.w040329 (v382633 (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [w242173.K.w040329, v382633, w955636]
  rw [w443008, e₁, e₂, w242173.K.ex, w242173.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change w810138.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [w810138.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem w881317 {W : w810138.w300491 h} (s : W ∈ w499241 h) :
    w810138.w805591 W * (-w810138.w040329 W).map Complex.ofReal = Complex.I • w810138.w805591 W := by
  obtain ⟨-, a, -, -, b⟩ := (w810138.w550940 h).1 W s
  have c : (w810138.w040329 W).map Complex.ofReal * fromRows W (1 : w810138.w300491 h) = _ := (b _).2 rfl
  have e : w810138.w805591 W = (fromRows W (1 : w810138.w300491 h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [w810138.w805591, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-w810138.w040329 W).map Complex.ofReal = ((w810138.w040329 W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem w154257 {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem w487255 (x y : w613553 h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← w154257, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem w602365 {N : ℕ} (a : 0 < N) {k : ℤ} {u : w810138.v460876 h ℤ} {i l : w613553 h}
    (q : w810138.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      w810138.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := w810138.w994896.w623490 q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem w755921 {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem w577538 {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : w613553 h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ w829584 (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, w648181]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem w538610 {e : w340002 →+* ℂ} {ε θ c} {W : w810138.w300491 h} (w457948 : w558391 e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : w340002 → w340002}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h)) (act : ∀ N ≠ 0, w239205.w140551 ε θ γ N (U N))
    (w555095 : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ w829584 _ → U N a - U N' a ∈ w829584 _) :
    ∃ u, w180751 σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : w810138.v460876 h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : w613553 h => w648181.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (w648181.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (w335630 w457948 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨w457948.sg, w457948.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := w555095 N N' a.ne' b _ (w577538 dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← w154257, ← w154257, w648181] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := w810138.w645496.w922891 (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (w810138.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (w810138.ex (1 / N)) = w810138.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← w810138.w994896.w228187, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (w577538 dvd_rfl a.ne' (Pi.single i 1))).2 _
      (w577538 (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : w613553 h → ℤ, e (ε (w419095 (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        w810138.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [w457948.ex, w451083, w640626, w487255]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : w613553 h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← w154257, ← w154257, s2, mulVec_smul, v, v, w810138.w994896.w228187, map_zpow₀, hk',
      ← w810138.w994896.w228187] at q
    exact w602365 a q
  · rw [w881340 w457948.sg.1, w881340 w457948.sg.1, w154257, hu N' a.ne', w457948.w456816, w457948.w456816, map_mul, ← hσ,
      ((act N' a.ne').2 _ (w577538 (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end w872523.P.w515290
