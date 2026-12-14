import P.M30467
import P.M26853
import P.M82549

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex Filter Topology
open w581521.v783488 (v511422 w129407)
open w581521.w240050.w298079 (v567050 v509967)
variable {D : w063846} (K : w240050.w151962 D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : w427199 D.n ℂ) (v : Fin K.N → ℂ)

def w321856 : Fin K.N → ℂ := ∑ i, w069117 (v511422 t) v ((v511422 t v)⁻¹ᵀ i) i
def w368920 : w295602 D.n ℂ := f670928 K *ᵥ (2 : ℂ) • w321856 K t v
def w991681 : w427199 D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (w368920 K t v)
def w948597 : w427199 D.n ℂ := D.e2 (-w368920 K t v) * D.e2 (-(K.B *ᵥ v))
def w743629 : w988684 D (Fin K.N) := D.e2 (K.B *ᵥ v) * (f670928 K * (v511422 t v)ᵀ)
def w123711 := w354531 K e (w991681 K t v) (v511422 t v) (v511422 t v)⁻¹
def w487802 := w401805 K e Ψ (w991681 K t v) (w948597 K t v) (v511422 t v) (v511422 t v)⁻¹
def w131897 (r : Fin K.N) := w487802 K t e Ψ v * w069117 (w123711 K t e) v ((v511422 t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem w116488 {x : w295602 D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [w063846.e2, w846479, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem w776193 (u : Fin K.N → ℂ) : ad D.L ℂ (f670928 K *ᵥ u) ^ 3 = 0 := w307637 fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (v783488.w851393.w850106 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (v783488.w851393.w778835 D.mem)
    (v783488.w851393.shift (w118095 K u)) b)
theorem w157479 (u : Fin K.N → ℂ) : ad D.L ℂ (f670928 K *ᵥ u) * f670928 K = 0 ∧ K.A * ad D.L ℂ (f670928 K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (f670928 K *ᵥ u) * f670928 K = 0 := by
    have := w433438 (w964983.P.w085426 w964983.P.w350410 (w118095 K u)) (f670928 K)
    rwa [w463907, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← w958124, Matrix.mul_assoc, ← neg_neg (w825663 D.L ℂ * _), ← w003932, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem w747124 : w991681 K t v * f670928 K = D.e2 (K.B *ᵥ v) * f670928 K ∧ K.A * w948597 K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := w157479 K ((2 : ℂ) • w321856 K t v)
  refine ⟨?_, ?_⟩
  · rw [w991681, Matrix.mul_assoc]; congr 1
    simp only [w063846.e2, w368920, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [w948597, ← Matrix.mul_assoc]; congr 1
    simp only [w063846.e2, w368920, sq, w846479, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, w433438 b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem w878146 : w271337 (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ w069117 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((w447472 D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem v231836 {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (w309973 : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (v511422 t v).det ≠ 0) (n' : (v511422 t (f v)).det ≠ 0) {ι : Type} {z : w427199 D.n ℂ}
    {A : (Fin K.N → ℂ) → w988684 D ι} (a : w271337 A v) (a' : w271337 A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    w069117 A (f v) ((v511422 t (f v))⁻¹ᵀ r) = z * w069117 A v ((v511422 t v)⁻¹ᵀ r) := by
  have c : v511422 t (f v) *ᵥ fderiv ℂ f v ((v511422 t v)⁻¹ᵀ r) = v511422 t v *ᵥ (v511422 t v)⁻¹ᵀ r := funext fun b => by
    rw [← w129407, ← w129407, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) w309973]
    rfl
  have c' := congrArg ((v511422 t (f v))⁻¹ *ᵥ ·) c
  simp only [← v345744, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← w716633 a' w309973, w741565 h, ((w271337.const z).mul a).2, w710913, Matrix.zero_mul, zero_add]
variable (w109143 : N.w781405)
include w109143
theorem v997628 : w954675 D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((w109143 D).1 _ (v509967 w109143 (v567050 K v))).2, w116488 (v509967 w109143 (v567050 K v))⟩
theorem v749107 (m : w698470 e Ψ) (n : (v511422 t v).det ≠ 0) : w300491 e (w991681 K t v) (w948597 K t v) (v511422 t v) (v511422 t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.f670928 K).2.1, zero_mulVec])
  have b := m.e2 (x := w368920 K t v) (by rw [w368920, mulVec_mulVec, (m.f670928 K).1, zero_mulVec])
  exact ⟨(v997628 K w109143).1.mul ((w109143 D).1 _ (w776193 K _)).2, by
    rw [w991681, w948597, mul_assoc, w433438 (w116488 (x := w368920 K t v) (w776193 K _)), one_mul, (v997628 K w109143).2], nonsing_inv_mul _ n.isUnit,
    by rw [w991681, w433438 a.1, b.1], by rw [w991681, mul_assoc, b.2, a.2]⟩
theorem w544493 : w271337 (fun w => D.e2 (K.B *ᵥ w)) v ∧ w069117 (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← w343292, w240050.w298079.w074524 (v567050 K _) (v567050 K _), w611040]
  have z := w240050.w298079.w881442 c (v509967 w109143 (v567050 K _)) (by rw [← w512220, ← mulVec_add, v509967 w109143 (v567050 K _)])
    (by rw [← w550753, ← mulVec_sub, v509967 w109143 (v567050 K _)])
  obtain ⟨a, a'⟩ := w878146 K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : w427199 D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [w063846.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := w069117 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    w069117 (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem w398810 (a : w271337 (v511422 t) v) : w271337 (w743629 K t) v ∧ w069117 (w743629 K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (f670928 K * (v511422 t v)ᵀ) + f670928 K * (w069117 (v511422 t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (w271337.const (f670928 K)).mul (B := fun w => (v511422 t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (w544493 K w109143 (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (w544493 K w109143).2, w710913, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem v102015 (a : w271337 (v511422 t) v) (n : (v511422 t v).det ≠ 0) :
    w991681 K t v *ᵥ v337716 D.y₀ = (-2 * I) • ∑ i, (w069117 (w743629 K t) v ((v511422 t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (w069117 (w743629 K t) v ((v511422 t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • v337716 D.y₀ + f670928 K *ᵥ w321856 K t v) := by
    rw [← w777358 K (nonsing_inv_mul _ n.isUnit), w321856, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(w398810 K w109143 a).2]; rfl
  have c : ad D.L ℂ (w368920 K t v) *ᵥ v337716 D.y₀ = -I • w368920 K t v := by rw [w605519, neg_smul]; exact congrArg _ (w118095 K _)
  rw [b, w991681, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [w063846.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, w567354, w368920, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem w017316 : (w743629 K t v)ᵀ * w825663 D.L ℂ = v511422 t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((v997628 K w109143 (v := v)).1.w825663 (v997628 K w109143).2)
  simp only [mul_assoc, (v997628 K w109143).2, mul_one] at this
  simp only [w743629, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, w433438 (w958124 K)]
variable (ch : N.w722121)
include ch
theorem w392085 {y : w295602 D.n ℝ} (hy : y ∈ D.X) (x : w295602 D.n ℂ) : (D.v132842 y *ᵥ x = x ↔ ∃ u, w991681 K t (K.cd y) *ᵥ f670928 K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ w948597 K t (K.cd y) *ᵥ x = 0) := by
  have i := (v997628 K w109143 (v := K.cd y)).2
  have m := w964983.P.w171605 ch w109143 hy
  have c := (w240050.w298079.v537254 (RingHom.id ℂ) w964983.P.w350410 (w964983.P.w667821 ch w109143 hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (w991681 K t _), mulVec_mulVec _ K.A, w747124 K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * w825663 D.L ℂ) *ᵥ ((w964983.P.E D y)⁻¹ * D.v132842 y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, w072960, mulVec_mulVec, mul_assoc, m.b, w433438 (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← w463907, ← Matrix.mul_assoc, mulVec_mulVec, w433438 m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (w964983.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← w798321, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.w085426.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem w527896 (w040329 : w240050.w650551) {τ : Fin K.N → w295602 D.n ℝ → ℂ} {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (v089970 γ x) = τ b x)
    (w573381 : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (v089970 γ (K.pt v)))) :
    w743629 K (fun b w => τ b (K.pt w)) (K.cd (v089970 γ (K.pt v))) = w964983.v930430 D γ * w743629 K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨w617143, -, w209388⟩ := w964983.P.w611667 g
  obtain ⟨hy, ev⟩ := K.bij.1 v w573381
  have hy' := (w209388 _ hy).1
  have u := mul_nonsing_inv _ w617143.1
  have k : (w743629 K (fun b w => τ b (K.pt w)) (K.cd (v089970 γ (K.pt v))))ᵀ * w825663 D.L ℂ * w964983.v930430 D γ =
      (w743629 K (fun b w => τ b (K.pt w)) v)ᵀ * w825663 D.L ℂ := by
    rw [w017316 K w109143, w017316 K w109143]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((w040329 D K _ w617143 _ hy _ (w209388 _ hy)).2.2.2 0 (τ b) ((w240050.w298079.w102694 K hy').2 (a' b))).2 x
    have q : (fun w => w240050.w367446 D (w964983.v930430 D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds w573381] with w hw
      have hx := (K.bij.1 w hw).1
      rw [w240050.w367446, (w040329 D K _ w617143 _ hx _ (w209388 _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [w240050.w298079.w421005 K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, w240050.w367446,
      (w040329 D K _ w617143 _ hy _ (w209388 _ hy)).1, w240050.w298079.w421005 K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← w129407]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (w954675.w825663 w617143.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((w964983.v930430 D γ)⁻¹ * (w825663 D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, w433438 u, one_mul, w456038, Matrix.mul_one] at this
  exact transpose_injective this

end w399838.v999912.w387038
