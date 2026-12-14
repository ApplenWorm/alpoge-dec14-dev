import P.M83250
import P.M87072
import P.M02744
import P.M89814
set_option autoImplicit false

theorem w249175.P.w702451 (he : w249175.v931748) (hk : w249175.w678707) : w249175.w210925 := by
  intro g e W c ε θ w457948 R H hR ev w636601 L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := w665443.w721285 e i
  choose ζ hζ w112077 using fun b : w242173.K.w529675 (Fin g) R => w665443.v485831 e (by positivity : 0 < 2 * R ^ 2) (w595962.w864774 b)
  have w971033 : ∀ b : w242173.K.w529675 (Fin g) R, w242173.K.v749107 b = w123946.v382633 (w123946.w837989 b) := fun b =>
    Prod.ext (funext fun i => by simp [w242173.K.v749107, w123946.v382633, w123946.w837989]) (funext fun i => by simp [w242173.K.v749107, w123946.v382633, w123946.w837989])
  have eq : ∀ b, κ * i (y b) = w595962.w855666 b * w242173.K.w385834 W (w242173.K.v749107 b) := fun b =>
    (congrFun hy b).symm.trans (w595962.w360781 w457948.sg.1 b)
  have w269957 : κ ≠ 0 := fun q => w242173.K.w421579.w937067 w457948.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : w242173.K.w385834 W (w242173.K.v749107 b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [w242173.K.v821038, w242173.K.v159054, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (w242173.K.w529675 (Fin g) R)
  have val : ∀ b, w123946.w972854 4 ε θ ((1 / 4 : ℚ) • w123946.w837989 (σ.symm (σ b))) 0 = θ (w123946.w837989 b) := fun b => by
    have p0 : w123946.w837989 (0 : w242173.K.w529675 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [w123946.w837989]) (funext fun i => by simp [w123946.w837989])
    have e0 : ε 0 = 1 := e.injective (by rw [w457948.ex]; simp [w242173.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • w123946.w837989 b = w123946.w837989 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : w123946.w419095 0 (w123946.w837989 b) = 0 := by simp [w123946.w419095]
    rw [σ.symm_apply_apply, w123946.w972854, p0, e1, add_zero, e2, e0, one_mul]
  have hz : w249175.ht (fun b => ζ b * θ (w123946.w837989 b)) ≤ H :=
    ((hk (Fin n × w242173.K.w529675 (Fin g) 4) _ (fun p => w123946.w972854 4 ε θ ((1 / 4 : ℚ) • w123946.w837989 (σ.symm p.1)) p.2) fun b => ζ b * θ (w123946.w837989 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (w636601 n fun k => (1 / 4 : ℚ) • w123946.w837989 (σ.symm k))
  have hy' : w249175.ht (j ∘ y) ≤ H := by
    rcases w665443.v477196 e (y := j ∘ y) (z := fun b => ζ b * θ (w123946.w837989 b)) (c := c) w269957
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, w112077, w971033, w457948.w456816]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (w123946.w837989 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith
