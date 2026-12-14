import P.M41786
import P.M67993

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module
open Complex Filter Topology
variable {D : w063846} {U : w508236 D.n} {x y b : w295602 D.n ℝ}

theorem w582146 {n : ℕ} {L : w148367 n} {R : Type} [Field R] (V : Submodule R (w295602 n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ w825663 L R *ᵥ x = 0) → w = 0) (z : w295602 n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ w825663 L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (w825663 L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (w825663 L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem w585499 (h : D.w496948 U y) : ∀ w ∈ w398963 U, (∀ x ∈ w398963 U, w ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun w579066 => (w429658 h.1 w579066).ne
    (k _ (add_mem a ((w398963 U).smul_mem _ (w922871 h.2.2 _ (w922871 h.2.2 w a)))))
theorem w630102 {w : w295602 D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) : ∀ x ∈ w398963 U, w729349 w ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((w934931 (W := LinearMap.ker (toBilin' (w825663 D.L ℝ) (w729349 w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [w729349, w825663, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem w503778 {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : w427199 n ℤ) (N : K) (V : Submodule K (w295602 n K))
    (κ : w427199 n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : w295602 n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem w360149 {n : ℕ} (i : Fin n) : w684624 (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [w684624, Pi.single_apply]
theorem w936179 {N : ℕ} (w314287 : 0 < N) (v : Fin D.n → w295602 D.n ℤ)
    (h : ∀ i, w684624 (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - w684624 (v i)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) :
    D.v547096 U N (of v)ᵀ :=
  ⟨w314287, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • w684624 a - b) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (w503778 (Int.castRingHom ℚ) (of v)ᵀ N U _ h (w684624 a))⟩
theorem w689488 (h : D.w496948 U y) : ∃ N v, D.v547096 U N v := by
  choose b w747348 w583709 using fun i => w582146 U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 h _ (w663332 a) (w630102 k)) j)) (Pi.single i 1)
  obtain ⟨N, w314287, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, w936179 w314287 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (w684624 fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [w684624, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (w747348 i), fun x a => by rw [smul_dotProduct, w583709 i x a, smul_zero]⟩
theorem w978733 (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.v132842 y * D.v132842 y = D.v132842 y := by
  rw [w992889, w957593]
  exact w392085 (w906345 (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem w020898 (w109143 : N.w781405) (h : D.w496948 U y) {N v} (p : D.v547096 U N v) (a : x ∈ D.X) :
    D.w746031 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.w496948 U x := by
  have k := w503778 (Int.castRingHom ℝ) v N (w398963 U) (w825663 D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ w398963 U) (funext fun j => by simp [w729349, w684624])).mp (w663332 p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [w729349, w684624, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (w630102 p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (w398963 U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (w585499 h _
      (sub_mem ((w398963 U).smul_mem _ (w663332 m)) (k _).1) (k _).2), mulVec_mulVec, ← ((w109143 D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (w585499 h _ (sub_mem (k _).1 (w922871 c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, w519622, (k z).2 _ (w922871 c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.w046811 x) := by
    rw [w063846.w046811, w108612]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.v132842 x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (w978733 a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (w978733 a).2, sub_self, zero_mul]⟩
theorem w279586 (h : D.w496948 U y) : Lie.w596062 D.L y b ∈ v015092 U ↔ b ∈ w398963 U := by
  have c : ∀ z ∈ w398963 U, v337716 z ∈ v015092 U := fun z a => w101330.2 fun φ =>
    w990276.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => w990276.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (w727829 b i))).mp
    (w101330.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((v015092 U).smul_mem I (c _ (w922871 h.2.2 b a)))⟩
theorem w301751 (h : D.w496948 U y) : finrank ℂ (D.slice U y) = D.w457948 U y := by
  have e : (w398963 U ⊓ D.pp y).map (w849963 D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(w279586 h).2 a.1, _, w154050 h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.w046811 y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, w063846.pm, mul_smul_comm, mul_sub, ← pow_succ', w063846.w046811,
        w178239 (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = v337716 u + I • v337716 v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [v337716]) (by simp [v337716])⟩
    rw [w549513] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [v337716] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(w279586 h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [v337716, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (w849963 D y) w782053 (w398963 U ⊓ D.pp y)).finrank_eq
  rw [e, w396689 h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : w148367 n} {t : ℂ}
theorem w010495 {A B : ℂ → w427199 n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : w295602 n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem w449583 (P : w427199 n ℂ) (y₀ y b₀ b₁ : w295602 n ℂ) {c : ℂ → w295602 n ℂ} {p : ℂ → w427199 n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → w295602 n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((w447472 L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ w010495 (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (w010495 ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem w050048 (m : b ∈ Lie.v142819 D.L y) : (1 - ad D.L ℂ (v337716 b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (v337716 b))⁻¹ * (1 + ad D.L ℂ (v337716 b))) *ᵥ v337716 y = v337716 (Lie.w389865 D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (v337716 b) = ofRealHom.mapMatrix (ad D.L ℝ b) := w108612 b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (w801708 _ _).symm
theorem w565477 {n : ℕ} {φ : w295602 n ℂ → ℂ} {S} {r : ℂ → w295602 n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem w692751 (ch : N.w722121) {f} (hf : D.w750543 f) {b₀ b₁ : w295602 D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.v142819 D.L y →
    Lie.w389865 D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.w389865 D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → w295602 D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (v337716 b₀ + s • v337716 b₁))⁻¹ * (1 + ad D.L ℂ (v337716 b₀ + s • v337716 b₁))) *ᵥ v337716 y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → w427199 D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → w295602 D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ v337716 D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨w456038, -, w475049, w303567⟩ := ((ch D).1 _ w253539).2 _ x
  obtain ⟨e0, e1⟩ := w050048 m
  rw [show v337716 (b₀ + t • b₁) = v337716 b₀ + (t : ℂ) • v337716 b₁ from funext fun i => by simp [v337716]] at e0 e1
  generalize Lie.w389865 D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, w063846.pm, w063846.w046811]
  have w694113 : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← w456038, hr, w063846.co, ← e2]
  have a := w449583 _ (v337716 D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← w694113] at w303567
  exact ⟨w565477 f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (w978733 w253539).1]⟩).eventually_mem (w303567 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← w694113]⟩

theorem w442372 (hc : Lie.w725101) (co : Lie.w264051) (ch : N.w722121) (w109143 : N.w781405) : F.w311857 := by
  intro D U y h
  obtain ⟨w456038, w303567, -, -, -, -, w475049⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, w915672⟩ := co D y h.1
  replace w475049 := fun b a => (w475049 b a).2.2 _ (w383338 h.2.1) (w922871 h.2.2)
  have d : ∀ N v, D.v547096 U N v → D.v699124 U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(w689488 h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (w582146 _ (w585499 h) y).imp fun a p => ⟨p.1, w796401.2 fun x m => w585499 h _ ?_ fun z c => ?_⟩, w078064 h, w958473 h.1,
    fun x a => ?_, w301751 h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => w020898 w109143 h p⟩
  · choose v w573381 using fun i => p.2 (Pi.single i 1)
    exact ⟨_, w936179 p.1 v (by simpa only [w360149] using w573381)⟩
  · rw [mulVec_sub, w605519]
    exact sub_mem (neg_mem (w922871 h.2.2 x m)) (w383338 h.2.1 x m a p.1)
  · exact (w519622 _ _ _).trans (neg_eq_zero.2 (p.2 _ (w383338 h.2.1 x m z c)))
  · obtain ⟨b, w747348, rfl⟩ := w456038.surjOn (c1.ge a)
    rw [(w915672 b w747348).1]
    exact ⟨fun m => ⟨(w279586 h).2 ((w475049 b w747348).1 m.2), _, w154050 h.1 (c2.le w747348.1)⟩, fun m => ⟨a, (w475049 b w747348).2 ((w279586 h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, w838305⟩, z, w617143, w020316⟩ := k
  obtain ⟨u, u1, rfl⟩ := w456038.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := w456038.surjOn (c1.ge w617143.1)
  obtain ⟨g, g1⟩ := w692751 (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := w692751 (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => w303567.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (w456038.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (w456038.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => w838305 ?_) fun k => w020316 ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (w456038.mapsTo (m t i)), (w475049 _ (m t i)).2 (add_mem ((w475049 u u1).1 x1.2)
      ((w398963 U).smul_mem t (sub_mem ((w475049 v v1).1 w617143.2) ((w475049 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end w581521.L
