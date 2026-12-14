import P.M72342
import P.M92753
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798
open w810138 (w478944 w890648)
open w581521.w964983 (v930430)

theorem w348245 {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (w464246 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (w107538 : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((w464246 h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((w464246 F a v x).div ((w464246 h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (w107538 F a z) (pow_mem hh e)) (mul_mem a (w107538 _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (w464246 _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem v365699 {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : w087111 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : w087111 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.v179057.smul d
theorem w307282 {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem w178691 {D : w063846} (ch : N.w722121) (aut : N.w781405) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.v132842 D.y₀) * D.e2 (-D.co D.y₀ y) * D.v132842 y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ w851393.w347119).2 y hy
  have i := w851393.w116488 D.mem (a1 ▸ w851393.w736555 D.mem _ : D.w046811 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ w851393.w347119).2.1 _ a1)).2 (v337716 D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := w851393.w366738 (w851393.w959996 hy) (Pi.single k 1)
  have z := w851393.w579066 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ (v337716 y - D.e2 (D.co D.y₀ y) *ᵥ v337716 D.y₀)).mulVecLin) I_mul_I
    (w851393.w778835 (w851393.w959996 hy)) (w851393.shift (a2.2 ▸ w851393.w366738 (w851393.w959996 hy) _)) e
  rw [mulVecLin_apply, L.w550753, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, w851393.w617225 (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.w046811 y *ᵥ _ = _ from z, mulVec_mulVec _ (D.w046811 _), mulVec_mulVec _ (D.e2 _), w063846.w046811,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def v511422 {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem w129407 {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (v511422 x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → w427199 n ℂ)
def w010438 (k : Fin N) (v : Fin N → ℂ) : w427199 n ℂ := ∑ p, (v511422 x v)⁻¹ p k • ((G v)⁻¹ * w069117 ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem w938897 (h : IsUnit (v511422 x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    w069117 ℂ G v w = G v * ∑ k, (v511422 x v *ᵥ w) k • w010438 x G k v := by
  simp only [w010438, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, w256645]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize v511422 x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem w869287 {s : (Fin N → ℂ) → Fin N → ℂ} {z : w427199 n ℂ} (w398810 : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (v511422 x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    w010438 x G k (s v) = w010438 x G k v := by
  obtain ⟨a1, a2, -, w560602⟩ := h v (.inl rfl)
  obtain ⟨w747348, w583709, w462446, w810668⟩ := h _ (.inr rfl)
  have e2 : ∀ w, v511422 x (s v) *ᵥ fderiv ℂ s v w = v511422 x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← w129407, ← w129407, this.fderiv_eq, fderiv_comp v (w462446 l).differentiableAt w398810]
    rfl
  have w694113 := w938897 w747348 w583709 (fderiv ℂ s v ((v511422 x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← w716633 (fun i l => (w810668 i l).differentiableAt) w398810, w741565 (e.mono fun _ hy => hy.1), w650030 _ w560602,
    w938897 a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at w694113
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 w583709).mul_left_cancel w694113).symm
theorem w919941 {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t w850611 : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (w087246 : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (w105579 : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (w377402 : ∀ k, T k ∈ 𝓠) (mG : w087111 𝓠 G) (w066881 : w850611 ∈ 𝓠) (w766643 : ∀ v, h v = (G v).det ^ 2 * t v * w850611 v ^ (k' + 1))
    (w784294 : ∀ v ∈ Ω, t v ≠ 0 → w850611 v = t v ^ (N + 1) * (v511422 (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (w087111 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, w087111 𝓠 (w010438 (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (w766643 v ▸ n))
  have m1 := mG.det
  have w894543 := w105579 t _ (mul_mem (pow_mem m1 2) (pow_mem w066881 (k' + 1))) fun v _ _ => by
    simp only [w766643, Pi.mul_apply, Pi.pow_apply]; ring
  have w258653 : w087111 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact w087111.smul (pow_mem w894543 j) mG
  have w743280 := v365699 w258653 (w105579 _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem w066881 (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [w766643, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have w382937 : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (w377402 k) w894543
  have w605206 := v365699 (f := v511422 fun k y => T k y / t y) (fun k p => w087246 _ (w382937 k) _) (w105579 _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem w066881 k'))) fun v w573381 z => by
      simp only [w766643, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← w784294 v w573381 (n1 v z)]; ring)
  refine ⟨w382937, w258653, fun k i l => ?_⟩
  simp only [w010438, Matrix.sum_apply]
  exact w971496 _ fun p => w087111.smul (w605206 p k) (w743280.mul fun i l => w087246 _ (w258653 i l) _) i l
theorem w584359 {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (v511422 (fun k y => T k y / t y) v).det := by
  refine w307282 _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : w063846} {c : w122178 D} {M : ℕ} (a : D.w499190 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def w443598 (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.w825404 (v930430 D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem w443598.mul (x : w443598 a 𝓗 w F) (y : w443598 a 𝓗 w' F') : w443598 a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v w573381 => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v w573381, y.2 γ v w573381]; ring⟩
theorem w443598.pow (x : w443598 a 𝓗 w F) (e : ℕ) : w443598 a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v w573381 => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v w573381, mul_pow, pow_mul]⟩
theorem w443598.det {G : (Fin c.N → ℂ) → w427199 D.n ℂ} (m : w087111 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.w825404 (v930430 D γ.1) (c.pt v) ^ w • (v930430 D γ.1 * G v)) :
    w443598 a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v w573381 => by
  have : (v930430 D γ.1).det ^ 2 = 1 := by
    rw [v930430, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v w573381, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem w443598.v952775 {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : w443598 a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : w443598 a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v w573381 => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v w573381, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨w674330, w399631, w514551⟩ := i γ v w573381 n
      rw [← b v w573381 n, ← b _ w674330 w399631, w514551, x.2 γ v w573381, pow_mul]
      ring⟩

theorem pre (w135551 : w964983.w658972) (w457948 : v824674) (w325679 : w580855) {ρ w418446 w193074} (w583643 : w371974 c M a ρ w418446 w193074)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → w427199 D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), w906474 ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.v132842 (c.pt v)) * G v * D.v132842 D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (v930430 D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => w010438 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q' ≠ 0 ∧
        w010438 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q * (MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, w107538, -, w499379⟩ := w457948 D c
  have w043532 := fun v w573381 => (c.bij.1 v w573381).1
  have w464246 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((w499379 _).1 ((hH F).1 h).1).congr c.op.1 fun v w573381 => congrArg F (c.bij.1 v w573381).2
  have up : ∀ φ ∈ D.w414667, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (w887782 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.w387038 M w φ → w443598 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v w573381 =>
    (congrArg φ (w583643.v749107 γ w573381)).trans (h.2 _ γ.2 _ (w043532 v w573381))⟩
  obtain ⟨k₀, w450000, full⟩ := hB.full
  have f2 : ∀ {w F}, w443598 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, w087246, w105579⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(w583643.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v w573381 n => ?_⟩
    rw [← w228282.w468798.w145791 w087246, ← congrArg F (c.bij.1 v w573381).2, w105579 _ (w043532 v w573381)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have w089370 : ∀ k, D.w387038 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have w896870 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (w089370 k)).2
  have w885046 := fun k => (f1 (w089370 k)).1
  have w271445 : ∀ γ : D.w499190 M, ∀ v ∈ c.Ω, D.w825404 (v930430 D γ.1) (c.pt v) ≠ 0 := fun γ v w573381 z => hB.model.ne _ (w043532 _ (h₁ γ v w573381).1)
    (funext fun k => (w896870 k γ v w573381).trans (by rw [z, zero_pow w450000.ne', zero_mul]; rfl))
  obtain ⟨j, w517287, g1, g2, w731638⟩ := ((tendsto_id.const_mul_atTop' w450000).eventually (w135551 D M hM h3 _ (w043532 _ hv1))).exists
  have w969539 : ∀ γ, ∀ v ∈ c.Ω, w517287 (c.pt (a γ v)) = D.w825404 (v930430 D γ.1) (c.pt v) ^ (k₀ * j) • (v930430 D γ.1 * w517287 (c.pt v)) :=
    fun γ v w573381 => (congrArg w517287 (w583643.v749107 γ w573381)).trans ((w731638 _ (w043532 v w573381)).2 _ γ.2)
  have mG : w087111 𝓗 fun v => w517287 (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨w850611, w665339, w784294⟩ : ∃ w850611, w443598 a 𝓗 ((c.N + 1) * k₀ + 1) w850611 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      w850611 v = θ (c.pt v) c₀ ^ (c.N + 1) * (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (w325679 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => w089370 _), fun v w573381 n => by
      rw [(c.bij.1 v w573381).2]
      exact w584359 (w464246 _ (w885046 c₀) v w573381) (fun k => w464246 _ (w885046 (f k)) v w573381) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  obtain ⟨h, w, w941228, w766643⟩ : ∃ h w, w443598 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (w517287 (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * w850611 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (w443598 a 𝓗 · _) (by ring))
      (((w443598.det mG w969539).mul (f1 (w089370 c₀))).mul (w665339.pow (k' + 1))), fun _ => rfl⟩
  clear f1 w089370 full hH w499379 up w135551 w457948 w325679
  obtain ⟨𝓠, le, w087246, w105579⟩ := w348245 c.op.1 w464246 w107538 w941228.1
  obtain ⟨m1, w066881, w894543⟩ := w919941 (j := j) (G := fun v => w517287 (c.pt v)) (fun φ x => (w087246 φ x).2.1) w105579 (le (w885046 c₀))
    (fun k => le (w885046 (f k))) (fun i l => le (mG i l)) (le w665339.1) w766643 w784294
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (w766643 v ▸ n))
  have w570428 : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (w517287 (c.pt v)).det ≠ 0) ∧
      IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • w517287 (c.pt v)).det := fun v w573381 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [w766643, w784294 v w573381 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => w517287 (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => w464246 _ (mG i l), w464246 _ (pow_mem (w885046 c₀) j), w464246 _ w941228.1,
    fun v w573381 => ⟨(w731638 _ (w043532 v w573381)).1, fun γ => ⟨_, pow_ne_zero _ (w271445 γ v w573381), w969539 γ v w573381⟩⟩, fun x y => ?_, w570428, fun k i l => ?_⟩
  · rw [w766643, w784294 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, w772004⟩ := w087246 _ (w894543 k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ w941228.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ w941228.v952775 mF w772004 fun γ v w573381 n => by
    have n' : h (a γ v) ≠ 0 := (w941228.2 γ v w573381).trans_ne (mul_ne_zero (pow_ne_zero _ (w271445 γ v w573381)) n)
    have k := fun u hu z => And.intro (w570428 u hu z).2.1 (And.intro (w570428 u hu z).2.2
      (And.intro (fun k => (w087246 _ (m1 k)).1 u hu z) fun i l => (w087246 _ (w066881 i l)).1 u hu z))
    refine ⟨(h₁ γ v w573381).1, n', congrFun (congrFun (w869287 (z := v930430 D γ.1) (h₁ γ v w573381).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ w573381 n, k _ (h₁ γ v w573381).1 n'])
      (mem_of_superset (c.op.1.mem_nhds w573381) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (w271445 γ y hy)
      beta_reduce
      rw [w969539 γ y hy, w896870 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [w896870 _ γ y hy, w896870 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (w271445 γ y hy))])
  refine ⟨Q, Q', fun v w573381 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v w573381 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v w573381 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v w573381 (n1 v n), mul_left_comm, ← p2 v w573381 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← w772004 v w573381 n, pow_succ, mul_assoc]

theorem v124797 : w468407 := by
  intro _ _ n0 ch aut w135551 w457948 w325679 w846424 D c M a ρ w418446 w193074 h₁ h₂ w583643 κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.w795163 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, w747348, w583709, w462446, w810668⟩ := pre w135551 w457948 w325679 w583643
    (fun γ v w573381 => ⟨((h₁ v w573381).2 γ).1, ((h₁ v w573381).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have w093729 : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v w573381 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds w573381)
      fun y hy => (hU y hy).2 (f k))) w).trans (w129407 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have w177911 : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v w573381 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.w464246 v w573381) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => w093729 v w573381 k w))
  have al : ∀ l, w073487 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (w846424 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v w573381 => z.2 v w573381.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v w573381 => ?_,
    fun v w573381 => ?_, isOpen_iff_mem_nhds.2 fun v w573381 => Filter.Eventually.and (U.isOpen.mem_nhds w573381.1)
      ((a3 v (sub v w573381.1)).continuousAt.eventually_ne w573381.2), ⟨hv1, w583709 (hU _ hv1).1 ((w177911 _ hv1).1 inj)⟩, fun _ w573381 => w573381.1,
    fun v w573381 => (w177911 v w573381.1).2 (w462446 v (sub v w573381.1) w573381.2).2.1, fun v w573381 => a2 v (sub v w573381.1),
    fun v w573381 => (w462446 v (sub v w573381.1) w573381.2).1, fun k i l v w573381 => (w810668 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v w573381.1) w573381.2).1, fun v w573381 z => (w938897 (w462446 v (sub v w573381.1) w573381.2).2.1 (w462446 v (sub v w573381.1) w573381.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (w093729 v w573381.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [w300216 γ (sub v w573381)]
    exact ((w747348 v (sub v w573381)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : w427199 D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (w583643.1 γ v).2.symm)⟩
  · have e := (w747348 v (sub v w573381)).1
    have w573381 := sub v w573381
    change (1 - D.v132842 D.y₀) * w193074.map (MvPolynomial.eval v) * G v * D.v132842 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(w583643.2 v).2, ← c.co w573381, mul_assoc, e, ← mul_assoc, w178691 ch aut (c.bij.1 v w573381).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := w810668 k i l
    obtain ⟨r1, -, r2, w080042, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, w073487 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => w810138.F.v343061 θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v w573381 => (congrArg _ ((hU v w573381.1).2 k).symm).trans (z.2 v w573381)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (w080042 _ (r1 _ _ Q' ar) fun v w573381 => (p v (sub v w573381.1) w573381.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v w573381 => (congrArg _ (p v (sub v w573381.1) w573381.2).2.2).trans (z.2 v w573381)⟩
end w581521.v783488
