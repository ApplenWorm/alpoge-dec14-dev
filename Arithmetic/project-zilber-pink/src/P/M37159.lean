import P.M94474
import P.M51786
import P.M69060

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.w736679
open Matrix Complex Filter Topology w581521.L
open w933418 (v088177 Frame)

theorem v236714 {F : Type} [Field F] {n : ℕ} {p : w427199 n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem w703119 {F : Type} [Field F] {n : ℕ} {p : w427199 n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := v236714 h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : w063846}
theorem w313531 (x : w295602 D.n ℂ) : (ad D.L ℂ x)ᵀ * w825663 D.L ℂ = -(w825663 D.L ℂ * ad D.L ℂ x) := w307637 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w519622, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem w112052 (x : w295602 D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (w084195 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (w825663 D.L ℂ)⁻¹)) (w313531 x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem w437150 (D : w063846) : (D.v132842 D.y₀).rank = w293545 D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.v132842 D.y₀).rank := by
  have t := w703119 (v783488.w851393.w078241 (D := D) D.mem)
  have z : (D.w046811 D.y₀).trace = 0 := w112052 _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := w703119 (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.w046811 D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [w063846.w046811, v783488.w851393.w307075, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.v132842 D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [w063846.v132842, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, w063846.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.v132842 D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [w293545, Nat.cast_injective this]; omega
theorem w481399 {e : w427199 D.n ℝ} (w140793 : w240050.w705121 D e) (v : w295602 D.n ℂ) (h : ad D.L ℂ v * D.w046811 D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := w178239 D.mem
  refine w240050.w620167.w001567 w140793 w240050.w620167.w347119 one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (v337716 D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (v337716 D.y₀) = 0 := m
    have k : ad D.L ℂ (v337716 D.y₀) *ᵥ (v337716 Z + ad D.L ℂ (v337716 D.y₀) *ᵥ ad D.L ℂ (v337716 D.y₀) *ᵥ v337716 Z) = 0 := by
      rw [mulVec_add, v783488.w851393.w778835 D.mem, add_neg_cancel]
    have e : ad D.L ℂ (v337716 Z) *ᵥ w = ad D.L ℂ (v337716 Z + ad D.L ℂ (v337716 D.y₀) *ᵥ ad D.L ℂ (v337716 D.y₀) *ᵥ v337716 Z) *ᵥ w := by
      rw [w512220, add_mulVec, w605519 (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [w343292, w611040, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, w343292, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (v337716 D.y₀) = 0 := m
    have m' : ad D.L ℂ (v337716 D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * w825663 D.L ℂ) m
      simp only [transpose_mul, mul_assoc, w313531, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, w313531, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (w084195 (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (v337716 D.y₀) *ᵥ w = 0 := w128633 D.mem (by rw [w343292, m, m', sub_zero])
    simp [this]

theorem v537254 (s0 : w722134) (sq : w979363) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (w085426 : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * (B * A)) (w484959 : ∀ x, w176945 D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.w046811 D.y₀ = 0 → (B * A) *ᵥ v = 0) (w445233 : (B * A) *ᵥ v337716 D.y₀ = v337716 D.y₀) :
    ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l), ∃ ν 𝒬 E₀, w681938 s H ν 𝒬 ∧ w439279 D s E₀ := by
  let c : Fin N → w427199 N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, w085426, Matrix.one_mul]
  have w779527 : B * A * B = B := by rw [Matrix.mul_assoc, w085426, Matrix.mul_one]
  have hc : ∀ x, v654344 c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, w963047, Matrix.mul_sum, Matrix.sum_mul]; simp only [w758509, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have w456038 : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have w475049 : ∀ x, v654344 c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have w303567 : ∀ x (M : w427199 D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w456038, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have w877789 : ad D.L ℂ (-I • v337716 D.y₀) = -I • D.w046811 D.y₀ := w758509 _ _
  have w144888 : v654344 c (A *ᵥ (-I • v337716 D.y₀)) ^ 3 = v654344 c (A *ᵥ (-I • v337716 D.y₀)) := by
    rw [w475049, pow_three, w303567, w303567, ← pow_three, w877789, smul_pow, w063846.w046811, w178239 D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, w884060, w733344, w113447⟩ := s0 N c (A *ᵥ (-I • v337716 D.y₀))
    ⟨fun i j k => by rw [en, en, w605519, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = v654344 c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), w475049, w343292,
        w303567, w303567, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * w825663 D.L ℂ * B := by
        ext i j
        rw [of_apply, w303567, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, w779527, ← w891079,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, w779527, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (w084195 D.mem) this)
      exact x0 (by simpa [w085426] using this)) w144888
    (fun z hz => by
      rw [w475049, hc, w303567] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, w779527, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, w445233, w877789, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [w085426, w779527, ae] using this)
  obtain ⟨𝒬, w136914⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) w144888
    simp only [pow_three] at this
    rw [← mul_assoc, w113447, mul_assoc, ← mul_assoc g, w113447, mul_assoc, w113447, ← mul_assoc, ← mul_assoc, w884060.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : v088177 := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.w779923 a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, w085426, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w884060)]
  have w583643 : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 w884060)]
  have w779923 : g * A * (-I • D.w046811 D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← w877789, ← w456038, ← w475049, ← Matrix.mul_assoc, w113447, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.w046811 D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun w779923 a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.w046811 D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.w046811 D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.v132842 D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [w063846.v132842, w063846.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have w986238 : B * A * D.w046811 D.y₀ = D.w046811 D.y₀ := by rw [w063846.w046811, (l _).1, w445233]
  have m1 : (Fintype.card {a // w a = 0}) = (D.v132842 D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, w583643, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, w063846.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, w986238, ← pow_two, ← w063846.pm, (w437150 D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, w136914⟩, m1.trans (w437150 D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, w779923⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← w456038, ← w475049, ← Matrix.mul_assoc, w733344, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (w484959 x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← w583643, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.v132842 D.y₀) = D.v132842 D.y₀ := by
      rw [← Matrix.mul_assoc, w583643, w063846.v132842, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, w986238]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem w988505 (s0 : w722134) (sq : w979363) : w462100 := fun D => by
  obtain ⟨e, w140793⟩ := w240050.w620167.ex D
  have E := w240050.w620167.w720830 D e w140793
  have w221971 : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, w085426, w925231⟩ := v236714 w221971
  refine v537254 s0 sq w085426 (by rw [w925231]; exact E.2.1) (by rw [w925231]; exact (w240050.w620167.w879939 w140793).w825663) (fun x => ?_) (by rw [w925231]; exact w481399 w140793)
    (by rw [w925231]; exact w240050.w620167.w082389 w140793 w240050.w620167.w347119)
  rw [w925231]
  refine ⟨fun h => w240050.w620167.w001567 w140793 w240050.w620167.w347119 (neg_ne_zero.2 I_ne_zero) w240050.w620167.w476498
    (fun w m => m.self_of_nhdsWithin w240050.w620167.w347119) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (v337716 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [w063846.w046811, ← w240050.w620167.w082389 w140793 hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end w581521.w704916.w736679
