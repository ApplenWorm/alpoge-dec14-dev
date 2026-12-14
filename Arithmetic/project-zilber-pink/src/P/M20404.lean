import P.M92172
import P.M66922
import P.M17148
import P.M94854
import P.M54926
import P.M43356

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter Topology
open w581521.w380013.A hiding w569586
open w933418 (w940399 v159054 v083616)
open w692049 (w277309)
open MvPolynomial (eval aeval vanishingIdeal)
variable {D : w063846} {C : D.v410370} {p d N : ℕ} {β : w427199 D.n ℚ} {U : w508236 D.n} {y : w295602 D.n ℝ}

theorem v930430 {n : ℕ} (B : w427199 n ℤ) (a : w295602 n ℤ) : w277309 B *ᵥ w684624 a = w684624 (B *ᵥ a) := funext fun i => ((Int.castRingHom ℚ).map_mulVec B a i).symm
theorem den [Fact p.Prime] (h3 : 3 < p) {v} (h : D.v547096 U N v) (u : w940399 D D d β) (c : d.Coprime p) {η} (g : η ∈ w234091 D p)
    (k : w342685 p β * η ∈ w784683 D p 3) (s : ∀ a ∈ U, η *ᵥ w929975 p a ∈ Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))) :
    D.v699124 (U.map β.mulVecLin) N := by
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  obtain ⟨π, hπ⟩ : ∃ π, (N : ℚ) • π = w277309 v := ⟨_, smul_inv_smul₀ n0 _⟩
  have e1 : ∀ j, w684624 (Pi.single j 1 : w295602 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [w684624, Pi.single_apply]
  have p0 := fun j => h.2 (Pi.single j 1)
  simp only [← v930430, ← hπ, e1, smul_mulVec, ← smul_sub, smul_dotProduct, smul_eq_zero_iff_right n0, U.smul_mem_iff n0] at p0
  have p1 : ∀ a, π *ᵥ a ∈ U := fun a => by
    rw [pi_eq_sum_univ' a, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul]; exact U.smul_mem _ (p0 j).1
  have p2 : ∀ x ∈ U, πᵀ *ᵥ w825663 D.L ℚ *ᵥ x = w825663 D.L ℚ *ᵥ x := fun x m => funext fun j => by
    have := (p0 j).2 x m
    rw [sub_dotProduct, sub_eq_zero, single_one_dotProduct, mulVec_single_one] at this
    exact this.symm
  have w450018 := (L.w084195 (R := ℚ) D.mem).isUnit
  have w042049 : πᵀ * (w825663 D.L ℚ * π) = w825663 D.L ℚ * π := mulVec_injective (funext fun a => by simp only [← mulVec_mulVec, p2 _ (p1 a)])
  have w182631 : πᵀ * w825663 D.L ℚ = w825663 D.L ℚ * π := by
    have := congrArg transpose w042049
    rw [transpose_mul, transpose_mul, transpose_transpose, L.w804354, mul_assoc] at this
    exact this.symm.trans w042049
  have w682313 : ∀ x ∈ U, π *ᵥ x = x := fun x m => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 w450018) (by
    rw [mulVec_mulVec, ← w182631, ← mulVec_mulVec, p2 x m])
  have w433707 : w825663 D.L (w119390 p) = w342685 p (w825663 D.L ℚ) := Matrix.ext fun _ _ => (map_intCast (w626589 p) _).symm
  have r := w282462 h3 g
  have q := w314679 (K := w342685 p (w825663 D.L ℚ)) (v := w342685 p π) ((w626589 p).map_det (w825663 D.L ℚ) ▸ w450018.map (w626589 p) :) ((w439922 πᵀ _).symm.trans (by rw [w182631, w439922]))
    (by rw [← w433707]; nth_rw 2 [← L.w954675.w825663 (B.w606218 h3 g).2 r]; rw [mul_assoc _ η, r, mul_one]) (w994853 h3 g)
    ((w439922 _ _).symm.trans (congrArg _ (mulVec_injective (funext fun a => (mulVec_mulVec _ _ _).symm.trans (w682313 _ (p1 a))))))
    (Matrix.ext_of_mulVec_single fun j => by
      rw [show (Pi.single j 1 : w295602 D.n (w119390 p)) = w929975 p (Pi.single j 1) from funext fun i =>
        (Pi.apply_single (fun _ => w626589 p) (fun _ => map_zero _) j 1 i).trans (by rw [map_one]) |>.symm]
      simp only [← mulVec_mulVec, w847931]
      exact Submodule.span_le (p := LinearMap.eqLocus (w342685 p π).mulVecLin .id).2 (Set.forall_mem_image.2 fun x m =>
        (w847931 π x).trans (congrArg _ (w682313 x m))) (s _ (p1 _)))
  obtain ⟨d0, i, hm, -, ⟨A, a⟩, A', a'⟩ := w991203.1 u
  have z : w277309 (A * v * A') = ((d * d : ℕ) : ℚ) • (β * w277309 v * β⁻¹) := by
    rw [w418333, w418333, a, a', smul_mul_assoc, smul_mul_smul_comm, Nat.cast_mul]
  obtain ⟨B', b⟩ := w062085 v387606 (mul_pos d0 d0) z (Nat.lt_pow_self (v387606 (p := p)).one_lt).le fun l => by
    have := ((K.w367226 (q := l) k).w078504 (w688415 v)).w078504 (w396064.1 k.2.2 l)
    have w : η * w342685 p (w692049.w277309 v) * η⁻¹ = w342685 p (w692049.w277309 v) := by
      rw [← hπ, Nat.cast_smul_eq_nsmul, w237476, map_nsmul, mul_smul_comm, smul_mul_assoc, ← w237476, q]
    rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ η, mul_assoc (w342685 p β), w, w803080 u, ← w439922, ← w439922] at this
  obtain ⟨m, n, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right (d * d))
  obtain ⟨B, b⟩ : ∃ B, w277309 B = β * w277309 v * β⁻¹ := ⟨m • (A * v * A') + n • B', by
    rw [show w277309 (m • (A * v * A') + n • B') = (m : ℚ) • w277309 (A * v * A') + (n : ℚ) • w277309 B' from Matrix.ext fun _ _ => by
        simp only [w277309, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul], z, b,
      smul_smul, smul_smul, ← add_smul, show (m : ℚ) * _ + n * _ = 1 by exact_mod_cast e, one_smul]⟩
  refine ⟨h.1, fun a => ⟨B *ᵥ a, ?_⟩⟩
  rw [← v930430, b, ← hπ, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec]
  refine ⟨⟨_, U.smul_mem _ (p1 _), rfl⟩, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  nth_rw 1 [← one_mulVec (w684624 a)]
  rw [← i, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, ← vecMul_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec x,
    mulVec_mulVec x, ← mul_assoc, L.w954675.w825663 hm.1 i, ← smul_sub, smul_dotProduct, sub_dotProduct, ← vecMul_transpose π, ← dotProduct_mulVec,
    p2 x m, sub_self, smul_zero]
theorem w729383 (h : D.w668408 U y) : D.v460018 U y = D.v460018 U 0 := Set.ext fun x => and_congr_right fun _ => by
  rw [sub_zero]; exact (w398963 U).sub_mem_iff_left h.2.2
variable (C U) in
def w430761 (v : Fin (C.r 3) → ℂ) : Prop := ∀ F ∈ vanishingIdeal ℂ (v568754.v990159 (fun _ => 1) (C.θ 3) (D.v460018 U 0)), ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0
theorem w473680 {σ τ : Type} (x : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (P) : eval x (aeval g P) = eval (fun k => eval x (g k)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval x).comp (aeval g : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
theorem w152799 {ι κ : Type} {n : ℕ} (ε : Option (Option ι) ≃ Fin (n + 1)) {S : Set (κ → ℂ)} (h : v568754.w879198 S n) (i) (I : Option ι → κ) :
    ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧ ∀ v : κ → ℂ, v i ≠ 0 → (∀ F ∈ vanishingIdeal ℂ S, ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0) →
      eval (fun j => v (I j) / v i) R = 0 := by
  obtain ⟨R, w575353, r⟩ := h fun k => .X ((ε.symm k).elim i I)
  obtain ⟨w, hw⟩ : ∃ w, eval w (R * .X (ε none)) ≠ 0 := not_forall.1 fun h => mul_ne_zero w575353 (MvPolynomial.X_ne_zero (ε none))
    (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hw
  refine ⟨aeval (fun k => (.C (w (ε none)) * (ε.symm k).elim 1 .X : MvPolynomial (Option ι) ℂ)) R, fun z => hw.1 ?_, fun v v0 z => ?_⟩
  · have := congrArg (eval fun j => w (ε (some j)) / w (ε none)) z
    rw [w473680, map_zero] at this
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [mul_div_cancel₀ _ hw.2]
  · have := z _ r _ (div_ne_zero hw.2 v0)
    rw [w473680] at this
    rw [w473680]
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [v0, div_mul_eq_mul_div, mul_div_assoc]
theorem rel (rk : v568754.w946046) {ι : Type} [Fintype ι] (i) (I : Option ι → Fin (C.r 3)) (U) : ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧
    ∀ y, D.w668408 U y → D.w457948 U y = Nat.card ι → ∀ v, v i ≠ 0 → w430761 C U v → eval (fun j => v (I j) / v i) R = 0 := by
  by_cases h : ∃ y, D.w668408 U y ∧ D.w457948 U y = Nat.card ι
  · obtain ⟨y, a, b⟩ := h
    have r := rk D 3 _ (C.θ 3) _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 U y (L.w115923 a)
    rw [w729383 a] at r
    exact (w152799 (Fintype.equivFinOfCardEq (by simp [b])) r i I).imp fun R u => ⟨u.1, fun _ _ _ => u.2⟩
  · exact ⟨1, one_ne_zero, fun y a b => (h ⟨y, a, b⟩).elim⟩
theorem v279909 {e : Loc p} {Λ} {Z₀ : w295602 e.s.N e.w.V} (l : w135607 e.H e.μ Λ Z₀) {t : e.w.V} (t0 : t ≠ 0) (P : MvPolynomial _ ℂ)
    (h : ∀ Z, w135607 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → eval (e.w.V.subtype ∘ Z) P = 0) (Z) (z : w135607 e.H e.μ Λ Z) : eval Z P = 0 := by
  have ev : ∀ s, (aeval (fun i => Polynomial.C (Z₀ i : ℂ) + Polynomial.C (Z i - Z₀ i) * .X) P).eval s =
      eval (fun i => Z₀ i + (Z i - Z₀ i) * s) P := fun s => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom s).comp (aeval _ : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
  obtain ⟨j, hj⟩ := Q.w244142 e (fun i => Z i - Z₀ i) one_pos
  have := ev 1
  rw [Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (t : ℂ) * p ^ j * k)
    (fun _ _ q => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (fun u => t0 (Subtype.ext u)) (pow_ne_zero j
      (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))) q)) fun k => (ev _).trans (Eq.trans (congrArg (eval · P) (funext fun i => ?_))
      (h (fun i => Z₀ i + t * (k * ⟨_, (e.w285451 _).2 (hj i)⟩)) (fun i n => by_contra fun m => n (Subtype.ext ?_)) fun i => by simp)))] at this
  · simpa using this.symm
  · simp
    ring
  · simp [show Z₀ i = 0 from by_contra fun u => m (l i u), show Z i = 0 from by_contra fun u => m (z i u)]

theorem v224196 (w474034 : w914429) {e : Loc p} (v : w590302 p e.w.V) (γ : w161820 e.H e.μ e.w.V) (Λ : w476069.v574918 e.l) {κ : Type} [Fintype κ]
    (G : κ → MvPowerSeries (Fin e.s.m) e.w.V) (i : Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec)
    (M : ℕ → w427199 e.s.N e.w.V) (a : ∀ n, w231902 e.H ⊤ (1 + (p : e.w.V) ^ (n + 2) • M n))
    (r : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ, R ≠ 0 ∧ ∀ n Z (ev : _ →ₐ[e.w.V] e.w.V),
      w135607 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ^ 2 ∣ Z i) → w925180 e.H e.μ (ex e.H (-v602423 e fun k => p * ev (.X k)) *
        (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) → eval (fun j => (ev (G (I j))).1) R = 0) :
    ∃ n n', n < n' ∧ ∃ Z₀ t, w135607 e.H e.μ Λ Z₀ ∧ t ≠ 0 ∧ ∀ Z, w135607 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → ∃ Z' W, w135607 e.H e.μ Λ Z' ∧
      w135607 e.H e.μ ⊤ W ∧ w925180 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) ∧
        w925180 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n' + 2) • M n') * ex e.H Z') := by
  classical
  obtain ⟨_, j, hj⟩ := e.cp
  obtain ⟨ω, hω⟩ : ∃ ω : e.w.V →+* ℂ_[p], ∀ a, ω a = j a := ⟨j.toRingHom.comp e.w.V.subtype, fun _ => rfl⟩
  have w162549 : ∀ a, ‖ω a‖ = e.v.ν a := fun a => by rw [hω, hj]
  have w127481 : Function.Injective ω := fun a b h => Subtype.ext (j.injective (by rwa [← hω, ← hω]))
  obtain ⟨τ, w565506⟩ := w127481.hasLeftInverse
  have w381718 : ∀ a, ‖a‖ ≤ 1 → ω (τ a) = a := fun a h => by
    obtain ⟨a, rfl⟩ := j.surjective a
    lift a to e.w.V using (e.w285451 a).2 (hj a ▸ h)
    rw [← hω, w565506]
  have w416359 : τ 0 = 0 := map_zero ω ▸ w565506 0
  have w106333 : ∀ {ι : Type} [Fintype ι] (w w' : ι → ℂ_[p]), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ k, e.v.ν (τ (w k) - τ (w' k) : e.w.V) ≤ ‖w - w'‖ :=
    fun w w' h h' k => by
      rw [← w162549, map_sub, w381718 _ ((norm_le_pi_norm w k).trans h), w381718 _ ((norm_le_pi_norm w' k).trans h')]
      exact norm_le_pi_norm (w - w') k
  obtain ⟨ev, e1, e2⟩ := w481299 v e.s.m
  choose ζ W h using fun n => v076777 v γ (dvd_pow_self (p : e.w.V) (n + 1).succ_ne_zero) (a n) Λ
  obtain ⟨L, L1, L2⟩ : ∃ L : ({k // e.H.wt (e.s.low k).1 ∈ Λ} → ℂ_[p]) × ({k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p]) →L[ℂ_[p]]
      Fin e.s.m → ℂ_[p], (∀ {w k} m, L w k = w.1 ⟨k, m⟩) ∧ ∀ {w k} m, L w k = w.2 ⟨k, m⟩ :=
    ⟨.pi fun k => if m : e.H.wt (e.s.low k).1 ∈ Λ then .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∈ Λ})) (.fst _ _ _)
      else .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∉ Λ})) (.snd _ _ _),
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_pos m]; rfl,
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_neg m]; rfl⟩
  obtain ⟨z, w617143, w020316⟩ : ∃ z : _ → w295602 e.s.N e.w.V, (∀ x, w135607 e.H e.μ Λ (z x)) ∧ ∀ x, z x = v602423 e fun k => p ^ 2 * τ (L (x, 0) k) :=
    ⟨_, fun x => w834083 fun k n => by_contra fun m => n (by rw [show L (x, 0) k = 0 from L2 m, w416359, mul_zero]), fun _ => rfl⟩
  choose c hc using fun n x k => ((h n _ (w617143 x)).2.2.2.1 (e.s.low k).1).2.1
  have p2 := pow_ne_zero 2 (v918797 (e := e))
  have key : ∀ n x, (v602423 e fun k => p * (p * τ (L (x, fun k => ω (p ^ n * c n x k.1)) k))) = W n (z x) := fun n x =>
    w352259 (h n _ (w617143 x)).2.1 fun k => by
      by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
      · rw [((h n _ (w617143 x)).2.2.2.1 _).1 m, w020316, w157924, sq, mul_assoc]
        exact congrArg (fun a => _ * (_ * τ a)) ((L1 m).trans (L1 (w := (x, 0)) m).symm)
      · rw [L2 m]
        dsimp only
        rw [w565506, eq_add_of_sub_eq (hc n x k), w020316, w157924,
          show L (x, 0) k = 0 from L2 m, w416359]
        ring
  have w084346 : ∀ t x x', (∀ k, t ∣ τ (x k) - τ (x' k)) → ∀ i, (p : e.w.V) ^ 2 * t ∣ z x i - z x' i := fun t x x' u => by
    rw [w020316, w020316]
    refine w096061 fun k => mul_sub ((p : e.w.V) ^ 2) _ _ ▸ mul_dvd_mul_left _ ?_
    by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
    · rw [show L (x, 0) k = x ⟨k, m⟩ from L1 m, show L (x', 0) k = x' ⟨k, m⟩ from L1 m]
      exact u _
    · rw [show L (x, 0) k = L (x', 0) k from (L2 m).trans (L2 (w := (x', 0)) m).symm, sub_self]
      exact dvd_zero t
  have w951349 : ‖ω p‖ < 1 := (w162549 _).trans_lt (v176317.trans_lt (v527400 (e := e)))
  have sd : HasStrictFDerivAt (fun w a => ω (ev (τ ∘ w) (G a))) (LinearMap.toContinuousLinearMap (of fun a k =>
      ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin) (L 0) := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c c0
    filter_upwards [Metric.closedBall_mem_nhds (0, 0) (lt_min c0 one_pos)] with w m
    obtain ⟨m1, w066881⟩ := max_le_iff.1 (show max ‖w.1‖ ‖w.2‖ ≤ _ from mem_closedBall_zero_iff.1 m)
    rw [le_min_iff] at m1 w066881
    have n := fun w m k => w106333 (ι := Fin e.s.m) w 0 m (norm_zero.trans_le one_pos.le) k
    simp only [Pi.zero_apply, w416359, sub_zero] at n
    obtain ⟨ρ, w288486, w468430⟩ := o097893 (f := Sum.elim (τ ∘ w.1) (τ ∘ w.2)) c0.le (Sum.forall.2 ⟨fun k => (n _ m1.2 k).trans m1.1,
      fun k => (n _ w066881.2 k).trans w066881.1⟩)
    obtain ⟨t, t1, t2⟩ := o097893 (norm_nonneg _) (w106333 _ _ m1.2 w066881.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => le_trans (Eq.trans_le ?_ (v456779.1 (e2 (G a) ρ t (τ ∘ w.1) (τ ∘ w.2)
      fun k => ⟨w468430 (.inl k), w468430 (.inr k), t2 k⟩))) ((map_mul e.v.ν ρ.1 t).trans_le (mul_le_mul w288486 t1 (e.v.ν.nonneg _) c0.le))
    rw [← w162549, map_sub ω, map_sub ω, map_sum ω]
    refine congrArg (fun s => ‖ω (ev (τ ∘ w.1) (G a)) - ω (ev (τ ∘ w.2) (G a)) - s‖) (show ∑ k, ω (p * MvPowerSeries.coeff
      (Finsupp.single k 1) (G a)) * (w.1 k - w.2 k) = _ from Finset.sum_congr rfl fun k _ => ?_)
    exact (by
      rw [map_mul ω _ (_ - _), map_sub, Function.comp_apply, Function.comp_apply, w381718 _ ((norm_le_pi_norm _ k).trans m1.2),
        w381718 _ ((norm_le_pi_norm _ k).trans w066881.2)])
  have w842588 : Function.Injective (of fun a k => ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun w u => by
      have : j.symm ∘ w = 0 := i (funext fun a => j.injective (mul_left_cancel₀ ((w127481.ne_iff' (map_zero ω)).2 v918797) (by
        have := congrFun u a
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, map_mul, mul_assoc, ← Finset.mul_sum, hω (MvPowerSeries.coeff _ _)] at this
        simpa only [mulVec, dotProduct, of_apply, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, Pi.zero_apply,
          mul_zero, map_zero, Finset.sum_const_zero] using this)))
      exact funext fun k => j.symm.injective ((congrFun this k).trans (map_zero _).symm)
  have iL : Function.Injective L := fun a b u => Prod.ext (funext fun k => (L1 k.2).symm.trans ((congrFun u k).trans (L1 k.2)))
    (funext fun k => (L2 k.2).symm.trans ((congrFun u k).trans (L2 k.2)))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → _ → {k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p], ∀ n x, φ n x = fun k => ω (p ^ n * c n x k.1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hφ] at key
  have lp : ∀ n, LipschitzOnWith (‖ω p‖₊ ^ n) (φ n) (Metric.ball 0 1) := fun n => lipschitzOnWith_iff_dist_le_mul.2 fun x m x' m' => by
    obtain ⟨t, t1, t2⟩ := o097893 (norm_nonneg _) (w106333 _ _ (mem_ball_zero_iff.1 m).le (mem_ball_zero_iff.1 m').le)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := ((h n _ (w617143 x)).2.2.2.2 _ _ (w617143 x')).1 (w084346 t x x' t2) (e.s.low k).1
    rw [Pi.sub_apply, hc, hc, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ v918797)] at this
    rw [Pi.sub_apply, hφ, hφ, ← map_sub, ← mul_sub, map_mul, map_pow, norm_mul, norm_pow, w162549 (_ - _)]
    exact mul_le_mul_of_nonneg_left ((v456779.1 ((dvd_mul_left t _).trans this)).trans t1) (by positivity)
  have w702372 : ∀ n, ‖φ n 0‖ ≤ (‖ω p‖₊ ^ n : NNReal) := fun n => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    simp only [hφ]
    rw [map_mul, map_pow, norm_mul, norm_pow, w162549 (c _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (v863990 _)
  have w072722 : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ_[p], R ≠ 0 ∧ ∀ n, ∀ x ∈ Metric.ball 0 (1 : ℝ),
      eval ((fun a => ω (ev (τ ∘ L (x, φ n x)) (G a))) ∘ I) R = 0 := fun I => (r I).elim fun R u =>
    ⟨R.map j.toRingHom, ((MvPolynomial.map_injective j.toRingHom j.injective).ne_iff' (map_zero _)).2 u.1, fun n x _ => by
      have := congrArg j.toRingHom (u.2 n _ (ev (τ ∘ L (x, φ n x))) (h n _ (w617143 x)).1 (fun i => by
        have := w096061 (e := e) (w' := 0) (w := fun k => p ^ 2 * τ (L (x, 0) k)) (t := p ^ 2) (fun k => by simp) i
        rw [← w020316, show v602423 e (0 : Fin e.s.m → e.w.V) = 0 by simp [v602423], Pi.zero_apply, sub_zero] at this
        exact sub_add_cancel (ζ n (z x) i) (z x i) ▸ dvd_add ((pow_dvd_pow _ (by omega)).trans ((h n _ (w617143 x)).2.2.2.1 i).2.2) this)
        (by simp only [e1, Function.comp_apply, key]; exact (h n _ (w617143 x)).2.2.1))
      rw [MvPolynomial.map_eval, map_zero] at this
      exact (congrArg (eval · _) (funext fun a => hω _)).trans this⟩
  have pi : ∃ n n', n ≠ n' ∧ ∃ x ∈ Metric.ball 0 (1 : ℝ), φ n =ᶠ[𝓝 x] φ n' := w474034 ℂ_[p] _ _ κ _ _ φ _ 1 one_pos
    (sd.comp 0 L.hasStrictFDerivAt) (w842588.comp iL) (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one w951349) (fun n => ⟨lp n, w702372 n⟩) w072722
  obtain ⟨n, n', ne, x, x1, w838305⟩ := pi
  wlog l : n < n' generalizing n n'
  · exact this n' n ne.symm w838305.symm (by omega)
  obtain ⟨δ, δ0, w930011⟩ := Metric.eventually_nhds_iff.1 w838305
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one δ0 w951349
  refine ⟨n, n', l, _, p ^ 2 * p ^ k, (h n _ (w617143 x)).1, mul_ne_zero p2 (pow_ne_zero k v918797), fun Z l d => ?_⟩
  obtain ⟨y, w223984, rfl, y2⟩ := ((h n _ (w617143 x)).2.2.2.2 _ Z l).2 d
  choose b hb using y2
  have w351761 : ∃ x', z x' = y ∧ dist x' x < δ := ⟨fun q => ω (τ (x q) + p ^ k * b (e.s.low q).1), (w020316 _).trans (w352259 w223984 fun q => by
    by_cases m : e.H.wt (e.s.low q).1 ∈ Λ
    · rw [eq_add_of_sub_eq (hb _), w020316, w157924, L1 m, L1 m]
      dsimp only
      rw [w565506]
      ring
    · rw [L2 m]
      exact ((congrArg _ w416359).trans (mul_zero _)).trans (by_contra fun u => m (w223984 _ (Ne.symm u)).2)), (dist_pi_lt_iff δ0).2 fun q => by
      rw [dist_eq_norm, map_add, w381718 _ ((norm_le_pi_norm x q).trans (mem_ball_zero_iff.1 x1).le), add_sub_cancel_left, map_mul, map_pow,
        norm_mul, norm_pow, w162549 (b _)]
      exact (mul_le_of_le_one_right (by positivity) (v863990 _)).trans_lt hk⟩
  obtain ⟨x', rfl, u⟩ := w351761
  exact ⟨_, _, (h n' _ w223984).1, (h n _ w223984).2.1, (h n _ w223984).2.2.1, by rw [← key, w930011 u, key]; exact (h n' _ w223984).2.2.1⟩

end w581521.w438664.w806956
