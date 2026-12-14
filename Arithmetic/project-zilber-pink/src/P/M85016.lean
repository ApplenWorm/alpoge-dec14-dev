import P.M06700

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Finset v747052 w581521.L w581521.Top.U Polynomial
open NormedSpace (exp)
open W (w039537 w093127 w137743 v699051 w748115 Pair)
open w926680 (w770535 w704127)
open E.w344946 (v325187 w327887 w112261 w540021 w480835)
variable {F : Type} [Field F] [NumberField F] {D₀ D : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* w427199 D.n ℚ} {ε : w427199 D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : w295602 D₀.n ℝ} {y v : w295602 D.n ℝ}
variable (ε G y₀) in
def v749107 (τ : F →+* ℝ) (y : w295602 D.n ℝ) : w295602 D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : w141995 D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem w141995.v276023 : 1 - ε.map τ ∈ v325187 D₀.L ℝ := sub_mem (one_mem _) (w327887.2 fun x =>
  (w240050.w620167.w823596.map (D := D₀) (fun x => (w327887.1 g.c x).symm) τ x).symm)
theorem w141995.v208596 : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem w141995.w421220 : v749107 ε G y₀ τ (w039537 ι y₀) = y₀ := by
  rw [v749107, w039537, mulVec_mulVec, show ι.map _ = _ from (w582862 τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem w141995.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (v749107 ε G y₀ τ y) * G.map τ := by
  rw [v749107, w512220, w112261 (g.v276023 τ), w327887.1 (g.v276023 τ), Matrix.add_mul, Matrix.mul_assoc, g.v208596, Matrix.mul_zero, add_zero, w540021 τ g.l]
theorem w141995.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (v749107 ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem w141995.v509008 (h₀ : y₀ ∈ D₀.X) (h₁ : w039537 ι y₀ ∈ D.X) (h : y ∈ D.X) : v749107 ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := w926680.A.w224524 h₁ h
  have a := w329105.1 (w193770 (w329105.2 (w540021 τ g.l v) :) :)
  have b := w329105.1 (w193770 (w329105.2 (show (1 - ε.map τ) * 0 = w581521.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← w327887.1 (g.v276023 τ), ← w112261 (g.v276023 τ), mulVec_mulVec, g.v208596, zero_mulVec, w611040]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [v749107, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact w421469 _ ((g.w421220 τ).symm ▸ h₀ : v749107 ε G y₀ τ _ ∈ _)
omit g in
theorem w941594 {t₀ t} (h : (w246276 F t₀, t) ∈ w287700 G ∧ Commute (w246276 F t₀) ε) (f₀ : w039537 t₀ y₀ = y₀) (f : w039537 t y = y) :
    w039537 t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ w039537 t₀ (v749107 ε G y₀ τ y) = v749107 ε G y₀ τ y := by
  have a : w093127 t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show w093127 t₀ = _ from (w582862 τ t₀).symm, ← w034225 τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (w093127 t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (w582862 τ t₀ ▸ h.2.map τ.mapMatrix : Commute (w246276 ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (w205635 F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : w427199 n ℚ} {X : w427199 m ℝ} {Y : κ → w427199 n ℝ}
include hτ
theorem w995999 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : w093127 (w357546 P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (w093127 ψ * Y i) * P.map (τ i) := by
  simp only [w182955 hτ, sum_mul, Matrix.mul_assoc, h]
theorem w123437 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (w093127 (w357546 P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (w093127 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [w995999 hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (w357546 P ψ).det ≠ 0)
include d
theorem w253639 {X' : w427199 m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map w735801).mul_left_cancel (by simp only [← w364151, w182955 hτ, sum_mul, Matrix.mul_assoc, h])
theorem v844016 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : w295602 m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (w093127 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (w093127 (w357546 P ψ) * X) *ᵥ v := by
  rw [w123437 hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map w735801) ?_))
  simp only [← w364151, w182955 hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem w141995.w770535 (g : w141995 D₀ D ι ω ε G) : v ⬝ᵥ w581521.w825663 D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ w581521.w825663 D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    w770535 D (w039537 ι y₀) v = ∑ i, w770535 D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : w063846, w581521.w825663 D.L ℝ = w093127 (w581521.w825663 D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.w825663] using w123437 hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [w926680.w770535, w063846.w569409, ← mul_neg, k, g.w825663]
  refine w123437 hτ (fun i => ?_) v v
  have := w329105.2 (g.ad (y := w039537 ι y₀) (y₀ := y₀) (τ i))
  rw [g.w421220] at this
  exact w329105.1 (w773085 (w533347 w073720 (w135551 (w012584 this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → w427199 m₀ ℚ} {w652736 a₀ : w427199 m₀ ℚ} {z₀ : w427199 m₀ ℝ} {t₀ : Fin 2 → w427199 D₀.n ℚ} {e₀ : Fin 2 → w427199 m₀ ℚ}
  {η : w427199 m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → w427199 m ℚ} {a : w427199 m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure w915289 : Prop where
  v : w915273 η P
  a2 : η ∈ Algebra.adjoin F {w246276 F a₀ * w246276 F a₀}
  h : (ε, η) ∈ v840495 F ρ₀
  w367541 : w246276 F a₀ * w246276 F a₀ * η = j • η
  r : ∀ k, (w371417 F ρ₀ (Gᵀ k), ρ k) ∈ w287700 P
  a : (s • w246276 F a₀, a) ∈ w287700 P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace w915289
variable (V : w915289 ε G ρ₀ a₀ η P s j ρ a) {A : w427199 m₀ F} {c : w427199 m ℚ}
include V
theorem w855561 (h : Commute A (w246276 F a₀)) : Commute A η := w542506 h (w301901 V.a2)
theorem w729349 {b : w427199 m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (w246276 F b) η := V.w855561 (Commute.map h.symm (w626589 F))
theorem r' (x : w295602 D.n ℚ) : (w371417 F ρ₀ (G *ᵥ w972854 F x), ∑ k, x k • ρ k) ∈ w287700 P := w072722.2 (by rw [w298162]; exact v957874 (fun k => w072722.1 (V.r k)) _)
theorem w999911 (τ : F →+* ℝ) (x) : P.map τ * v647467 ρ x = v647467 ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  v957874 (R := ℝ) (fun k => (w034225 τ (V.r k)).trans (by rw [w683921]; rfl)) x
theorem w656684 : w246276 F a₀ * w246276 F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.w367541, Matrix.smul_mul]
theorem w141433 : ((s ^ 2 * j) • 1, a * a) ∈ w287700 P := w072722.2 <| (w072722.1 (w052607 V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.w656684, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem v407895 (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ w287700 P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := w757506 V.w141433 Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, w301901 (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {w246276 F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ w287700 P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.v407895 s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), w072722.2 <| (w072722.1 (w052607 w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := w427199 m₀ F) r ▸ V.v407895 r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, w533347 b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, w052607 b d⟩
theorem v105279 (h : c * a = a * c) : ∃ C, (C, c) ∈ w287700 P ∧ C * w246276 F a₀ = w246276 F a₀ * C ∧
    ∀ b B, (w246276 F b, B) ∈ w287700 P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.v105279 fun f => (V.v407895 f).imp fun _ k => ⟨k.2, w542506 h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.w072517 u l w (V.w729349 rfl) (w542506 h k), fun b B p q r φ => w613096 φ (V.v.w072517 u p w (V.w729349 q) r)⟩
theorem v132881 : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.w215329 (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ w652736 a₀ z₀ t₀ e₀)
include p
theorem w537118 : ηᵀ * w246276 F w652736 = w246276 F w652736 * η := w158120 (w966118 p.cm.2.2.1) V.a2
theorem det : (w357546 P w652736).det ≠ 0 := V.v.det (V.w537118 p) p.cm.2.1
theorem v791575 {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.v132881 (by
    simpa [e, w757076] using (w072722.1 V.w141433).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • w246276 F a₀) * (x' • 1 + y' • w246276 F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • w246276 F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.w656684, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • w246276 F a₀, c) ∈ w287700 P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (w287700 P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact w533347 b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, w072722.2 ((w072722.1 (w052607 b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.w145165 h w302371 (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.w145165 (w072722.2 ((w072722.1 (w052607 h h' :)).trans (k _ _ _ _))) w073720 ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : w141995 D₀ D ι ω ε G)
include g
theorem w736839 (x) : w371417 F ρ₀ (G *ᵥ x) * η = w371417 F ρ₀ (G *ᵥ x) := by rw [(V.w855561 (w183173 p _)).eq, ← V.h, g.v062926]
theorem w344810 (u : w295602 D₀.n ℚ) : (w246276 F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ w287700 P := w072722.2 <| (w072722.1 (V.r' _)).trans (by
  rw [← w172034, mulVec_mulVec, g.i, V.h, ← (V.w855561 (w183173 p _)).eq, Matrix.mul_assoc, V.v.fix, w298162])
theorem w608099 (k) : (w246276 F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ w287700 P := by simpa [Pi.single_apply] using V.w344810 p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * w269734 ρ z y = w269734 ρ₀ z₀ (v749107 ε G y₀ τ y) * P.map τ := by
  have a : w371417 ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := w996612 w073720 (w151392 τ V.h) y₀
  have b : w371417 ℝ ρ₀ y₀ * η.map τ = η.map τ * w371417 ℝ ρ₀ y₀ := w298797 ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (w582862 τ (ρ₀ k) ▸ (V.w729349 (p.lie k k).2.2).map τ.mapMatrix : Commute (w246276 ℝ (ρ₀ k)) (η.map τ)) _
  rw [w269734, w269734, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.w999911, v749107, show v647467 ρ₀ (_ + _) = _ from map_add (w371417 ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem w707494 {b B} (h : (w246276 F b, B) ∈ w287700 P) (c : a₀ * b = b * a₀) (v) :
    (v647467 ρ v ^ 2 * w093127 B).trace = ∑ i, (v647467 ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * w093127 b).trace := by
  have k : ∀ k l, (w093127 (ρ k) * w093127 (ρ l) * w093127 B).trace = ∑ i, (w371417 ℝ ρ₀ ((G.map (τ i))ᵀ k) * w371417 ℝ ρ₀ ((G.map (τ i))ᵀ l) * w093127 b).trace := fun k l => by
    have := V.w736839 p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [w364151, w364151, w364151, ← map_mul, ← map_mul, show (w735801 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.v159054 (w052607 (w052607 (V.r k) (V.r l)) h), mul_assoc, (V.w729349 c).eq, ← mul_assoc, mul_assoc _ _ η, show w371417 F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, w683921, w683921, w582862]; rfl
  simp only [show ∀ x, v647467 ρ₀ x = w371417 ℝ ρ₀ x from fun _ => rfl, w326904]
  simp only [v647467, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ} (he : ∀ i, (w246276 F (e₀ i), e i) ∈ w287700 P)
  (ht : ∀ i, (w246276 F (t₀ i), t i) ∈ w287700 G ∧ Commute (w246276 F (t₀ i)) ε) (f₀ : ∀ i, w039537 (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem w749805 {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (v749107 ε G y₀ (τ k) y), w039537 (t₀ i) u = u →
    (v647467 ρ₀ u ^ 2 * w093127 (e₀ i)).trace = q * (u ⬝ᵥ w825663 D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : w039537 (t i) v = v) :
    (v647467 ρ v ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := by
  rw [V.w707494 hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.w770535 hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (w941594 _ (ht i) (f₀ i) f).1
theorem v908891 {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (w276667 : z ∈ Algebra.adjoin ℝ {w093127 a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : w039537 ι y₀ ∈ D.X) (w136914 : ∀ i, D.v463352 D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ w137743 D, w * t i = t i * w) ∧ w039537 (t i) (w039537 ι y₀) = w039537 ι y₀)
    (w514042 : ∀ v ∈ D.pp (w039537 ι y₀), (∀ i, w039537 (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (w357546 P w652736) a z t e := by
  have sk : ∀ A B, (A, B) ∈ w287700 P → Aᵀ * w246276 F w652736 = -(w246276 F w652736 * A) → Bᵀ * w357546 P w652736 + w357546 P w652736 * B = 0 := fun A B h k => by
    rw [v179057 h (w773085 h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have w221971 : ∀ i, e i * e i = e i := fun i => V.v.w145165 (w052607 (he i) (he i)) (he i) ((w675402 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have w986238 := fun i => (p.inv i).2.2.2.2.2.1
  have w353366 : ∀ i k, P.map (τ k) * w093127 (e i) = w093127 (e₀ i) * P.map (τ k) := fun i k => (w034225 _ (he i)).trans (by rw [w582862]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.w145165 (w996612 (w052607 (V.r i) (V.r k)) (w052607 (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (w828682 p _), V.v.w067924 V.a (V.r i) ((w183173 p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, w966118 p.cm.2.2.1, mul_smul_comm, smul_neg]), w403806 (V.v791575 p n).1 (V.v791575 p n).2, ?_, w276667, ω (s ^ 2 * j),
      (g.w481399 _).2 ⟨_, rfl⟩, fun i => V.v.w145165 (V.r' _) (w052607 V.w141433 (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(w136914 i).1, (w136914 i).2.1, (w136914 i).2.2.1,
      w221971 i, v179057 (he i) (he i) ((w675402 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (w675402 _ _))),
      V.v.w067924 V.a (he i) ((Commute.map (w986238 i) (w626589 F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.w749805 hτ p g he ht f₀ fun k => h.2 i _ (g.v509008 _ h₀ h₁ hy) (w941594 _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((w777707 (w221971 0)).symm.trans (rk.trans (w777707 (w221971 1)))), ?_, _, h₁, fun i => (w136914 i).2.2.2, w514042⟩
  · rw [show w972854 F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, w972854, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      w978064 p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [w357546, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (w246276 F w652736)ᵀ = -w246276 F w652736 from
      (congrArg (w246276 F) p.cm.1).trans (map_neg (w626589 F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [w995999 hτ hz, w182955 hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.w481399 w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : w246276 F (t₀ i) *ᵥ G *ᵥ w972854 F x = G *ᵥ w972854 F (t i *ᵥ x) := by rw [mulVec_mulVec, ← w072722.1 (ht i).1, ← w172034, mulVec_mulVec]
    exact ⟨fun h => V.v.w067924 (V.r' x) (he i) ((w905116 p i _).1 (by rw [k,        h])), fun h => g.g.w115801 (k.symm.trans ((w905116 p i _).2
      (V.v.w072517 (V.r' x) (he i) (V.w736839 p g _) (V.w729349 (w986238 i)) h)))⟩
  · have k := fun k => p.two i _ (g.v509008 (τ k) h₀ h₁ hy) (w941594 _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨w253639 hτ d fun l => (w329105.1 (w052607 (w012584 (w329105.2 (J l) :) 2) (w329105.2 (w353366 i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, w353366])), fun v u n => v844016 hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← w353366, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := w934031 (fun _ => w397363 p.cm.2.2.2.1) (W := w595371 (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [w458773 e0] at h ⊢
    simp only [mulVec_mulVec, fun i => w542506 (w986238 i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := w517429 (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.w069986 (w972854 F w)
  refine (w517429 (e 1) _).trans_le (Nat.add_le_add_left (w151758 (w := x₀) fun x h => ?_) _)
  rw [w458773 (w221971 0)] at h
  have k : ∀ A B x, (A, B) ∈ w287700 P → A *ᵥ P *ᵥ w972854 F x = P *ᵥ w972854 F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← w072722.1 h, ← w172034, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := w566004 (W := v642264 (w246276 F a₀) (w972854 F w)) (x := P *ᵥ w972854 F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((w458773 e0).2 ⟨(w677960 φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (w677960 φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [w972854, mulVec, dotProduct])⟩)
    exact ⟨_, w189860 m, (w172034 _ _).trans (congrArg (w972854 F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.w115801 ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.w855561 (w542506 rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end w915289

end w581521.w569026.w002806
