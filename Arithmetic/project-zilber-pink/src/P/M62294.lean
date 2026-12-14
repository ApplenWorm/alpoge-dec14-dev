import P.M40905
import P.M31884
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w708367
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740)
variable {D₀ D : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : w427199 D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}

theorem w234448 {ω : w427199 D.n ℚ} (h : ω ∈ w137743 D) : w823596 D (w343542 ω) := (v276023 h).map (Rat.castHom ℝ)
theorem w235192 {t P : w427199 D.n ℝ} (h : ∀ ω ∈ w137743 D, w343542 ω * t = t * w343542 ω) (p : P ∈ Submodule.span ℝ (w093127 '' w137743 D)) :
    P * t = t * P := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ t) (LinearMap.mulLeft ℝ t))).2
  (by rintro _ ⟨ω, w, rfl⟩; exact h ω w) p
theorem w443409 {P : w427199 D.n ℝ} (p : P ∈ Submodule.span ℝ (w093127 '' w137743 D)) : w823596 D P := fun x =>
  (w235192 (fun _ w => (w234448 w x).symm) p).symm
theorem w207129 {t : w427199 D.n ℚ} (h : ∀ ω ∈ w137743 D, ω * t = t * ω) {P : w427199 D.n ℝ} (p : w823596 D P) : P * w343542 t = w343542 t * P :=
  w235192 (fun ω w => by rw [← w932100, h ω w, w932100]) (w765029 p)
section
variable (a : v139598 D e) (S : Sc D₀ D (e * w343542 ι) e s)
include S
theorem w603763 : s * (e * w343542 ι) * s = s := by rw [Matrix.mul_assoc, S.w603763, S.w302158]
theorem w233073 : s * w343542 ι = s * (e * w343542 ι) := by rw [← Matrix.mul_assoc, S.w302158]
include a
theorem w057900 {t₀ : w427199 D₀.n ℝ} {t : w427199 D.n ℝ} (h : t * w343542 ι = w343542 ι * t₀) (c : ∀ P, w823596 D P → P * t = t * P)
    (c₀ : ∀ P, w823596 D₀ P → P * t₀ = t₀ * P) : s * t = t₀ * s := by
  have : t * (e * w343542 ι) = e * w343542 ι * t₀ := by rw [← Matrix.mul_assoc, ← c e a.1, Matrix.mul_assoc, h, Matrix.mul_assoc]
  calc s * t = s * (t * (e * w343542 ι * s)) := by rw [S.w603763, ← c e a.1, ← Matrix.mul_assoc, S.w302158]
    _ = t₀ * s := by
      rw [← Matrix.mul_assoc t, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c₀ _ S.pm.1, Matrix.mul_assoc, w603763 S]
theorem w555660 (b : w748115 D₀ D ι N X) (u : w295602 D₀.n ℝ) : s * ad D.L ℝ (w343542 ι *ᵥ u) = ad D₀.L ℝ u * s :=
  w057900 a S (w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩ u).symm (fun _ p => (p _).symm) fun _ p => (p _).symm
end
theorem w058865 (s₀ : v699051 D₀) (s₁ : v699051 D) (b : w748115 D₀ D ι N X) {A₀ : w427199 D₀.n ℝ} {A : w427199 D.n ℝ} (h : A * w343542 ι = w343542 ι * A₀)
    (c : ∀ P, w823596 D P → P * A = A * P) : D₀.n * A.trace = D.n * A₀.trace := by
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := v452872 s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := w686778 D₀
  have : (D₀.n : ℝ) • ∑ i, s i * (e i * w343542 ι) = (D.n : ℝ) • 1 := by
    rw [← mul_one (∑ i, _), ← f1, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [v139598.w361913 (fun i => (S i).pm) (q j), smul_smul, mul_comm, ← Nat.cast_mul, k _ (q j)]
  rw [← smul_eq_mul (D.n : ℝ), ← trace_smul, ← one_mul A₀, ← smul_mul_assoc, ← this, smul_mul_assoc, trace_smul, smul_eq_mul,
    ← mul_one A, ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum, trace_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_assoc, trace_mul_comm (s i), Matrix.mul_assoc (e i), ← h, ← Matrix.mul_assoc (e i), c _ (p i).1,
    Matrix.mul_assoc A, Matrix.mul_assoc A, (S i).w603763]
theorem w715038 (s₀ : v699051 D₀) (s₁ : v699051 D) (b : w748115 D₀ D ι N X) (y u : w295602 D₀.n ℝ) :
    D₀.n * w770535 D (w343542 ι *ᵥ y) (w343542 ι *ᵥ u) = D.n * w770535 D₀ y u := by
  have h := w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have w456816 : w178655 D.L (w343542 ι *ᵥ y) * w343542 ι = w343542 ι * w178655 D₀.L y := by
    simp only [w178655, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc _ (w343542 ι), h, Matrix.mul_assoc]
  change _ * (_ ⬝ᵥ w814766 D.L _ *ᵥ _) = _ * (_ ⬝ᵥ w814766 D₀.L _ *ᵥ _)
  rw [w814766, w814766, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u, w456816,
    ← mulVec_mulVec, w891079, w891079, mul_neg, mul_neg,
    w058865 s₀ s₁ b (by rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc])
      fun P p => by rw [← mul_assoc, ← p, mul_assoc, ← p, mul_assoc]]
theorem w951349 (h : v699051 D) : 0 < D.n := Nat.pos_of_ne_zero fun z => h.1 (funext fun i => (Fin.cast z i).elim0)
theorem w335479 (num : w181703) (w481399 : w175548) (s₀ : v699051 D₀) {y : w295602 D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : ∃ c : ℕ, ∀ D ι X, v699051 D →
    D.n ≤ n → w748115 D₀ D ι X X → w739545 D ((X + 2) ^ c) (w039537 ι y) := by
  obtain ⟨c, w481399⟩ := w481399 n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K', hK⟩ := (Set.finite_range fun i => w770535 D₀ y (w729349 (w684624 (Pi.single i 1)))).bddAbove
  obtain ⟨K, k⟩ := exists_nat_ge K'
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := w481399 D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, w087246, hq⟩ := w528726 b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, w684624 a ⬝ᵥ w825663 D.L ℚ *ᵥ w692049.w277309 ω *ᵥ ι *ᵥ w684624 (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (w684624 a ᵥ* w825663 D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (w684624 a ᵥ* w825663 D.L ℚ))) fun ω w x => by
      change (w684624 a ᵥ* w825663 D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = w684624 (Pi.single i 1) from funext fun j => by simp [w684624, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, w573381⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ w825663 D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← w573381]
    simpa [w684624, w692049.w277309, w433707, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have w456038 := ((num D l _ m _ m).2.2.2.2.2.2.2 (w729349 (w684624 a)) (ω.map Int.cast *ᵥ w729349 (w684624 v))).2
  rw [show w729349 (w684624 a) ⬝ᵥ w825663 D.L ℝ *ᵥ ω.map Int.cast *ᵥ w729349 (w684624 v) = (a ⬝ᵥ w825663 D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [w729349, w684624, w825663, mulVec, dotProduct]] at w456038
  have w475049 : w770535 D (w039537 ι y) (w729349 (w684624 v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := w715038 s₀ s₁ b y (w729349 (w684624 (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (w951349 s₀)
    have p0 := w842308 m (w343542 ι *ᵥ w729349 (w684624 (Pi.single i 1)))
    have t2 : w770535 D (w039537 ι y) (w343542 ι *ᵥ w729349 (w684624 (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) ((hK ⟨i, rfl⟩).trans k) (w842308 hy _) n.cast_nonneg))
    rw [w573381, w210580, ← w506176, w770535, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast w962675 _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (w456038.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left w475049 (by positivity)).trans_eq ?_)) (w842308 m _)
  push_cast; ring

theorem w261767 (num : w181703) (w481399 : w175548) : w040726 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.w996675.1
  obtain ⟨c₁, h1⟩ := w335479 num w481399 s₀ C.w996675.2.2.2 n
  choose c hc using fun i => ext s₀ (C.inv i).2.2.1
  refine ⟨c₁ + (c 0 + c 1) + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := v452872 s₀ s₁ b
  have h := w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have w109547 : ∀ i, w343542 (t i) * w343542 ι = w343542 ι * w343542 (t₀ i) := fun i => by rw [← w932100, (E i).1, w932100]
  have st : ∀ i j, s j * w343542 (t i) = w343542 (t₀ i) * s j := fun i j =>
    w057900 (p j) (S j) (w109547 i) (fun _ => w207129 (E i).2) fun _ => w207129 (C.inv i).2.2.1
  have fx : ∀ i v, w039537 (t₀ i) v = v → w039537 (t i) (w039537 ι v) = w039537 ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (w109547 i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, w526998 (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨w644953, w₀, q⟩ := C.w996675.2.1
    obtain ⟨ω, w, z⟩ := w810760 s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).w603763, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (w555660 (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : w427199 D.n ℚ}, (∀ ω ∈ w137743 D, ω * A = A * ω) → (∀ ω ∈ w137743 D, ω * B = B * ω) → ∀ ω ∈ w137743 D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := v584265 b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : w954675 D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ w447472 D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ w447472 D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (v276023 w).ad, (v276023 w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (v584265 b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.w996675.2.2.2
  have w085608 := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (w343542 (t i)) (w343542 (t i)) := ⟨by rw [← w932100, t2, w261683], fun x => by
      induction (w889875 : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [w506176, w691207, w691207, ← w932100, hm, w932100]
      | zero => simp [w611040]
      | add x z _ _ a b => rw [mulVec_add, w512220, w512220, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.v463352 D (t i) := ⟨v791575.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.v202846 (a := w039537 ι y₀) ((congrArg (· ∈ D.X) w085608).mpr m) (w915505 m) ((w770728 m).ge o)⟩
  refine ⟨io, t2, w085608, ?_, ?_⟩
  · obtain ⟨P, p1, p2, w042049, w182631⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := w686778 D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (w443409 p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, w042049])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (w951349 s₁).ne'))).1
    have w454102 := w603763 (S j')
    refine ⟨e j', w765029 (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := w182631 (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨w247127, w187560, w850106⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← w454102, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [w891079, ← w247127, ← (S j').w603763, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at w187560
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, w454102] at A
        exact (w891079 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using w187560))
      · rintro _ ⟨v, rfl⟩ w600593
        refine ⟨_, w850106 (w039537 ι _) ⟨w343542 ι *ᵥ v, ?_⟩ (fx i _ w600593), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (w555660 (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').w603763, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, w439204 a1, mul_one]
  obtain ⟨t', w087246, w105579, w358612⟩ := hc i D ι X X b
  obtain rfl := v584265 b w105579 (E i).2 (w087246.trans (E i).1.symm)
  refine ⟨w846888 (w846888 a1 io) (w886663 a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, w439204 a1],
    w278755 (v481606 (v481606 a2 w358612) (v532646 a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + (c 0 + c 1) := by fin_cases i <;> simp <;> omega
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end w581521.w569026.w708367
