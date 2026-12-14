import P.M87528

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K Polynomial IsLocalRing
open L (w954675)
open Lie (v298013)
open w692049 (w277309 w555103)
open w933418 (w940399 v159054 v083616)
open E (v734540)

theorem v759745 {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem w654888 {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem w005984 {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, w024994, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have w085608 := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at w085608 f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have w136914 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := w136914 θ i
  obtain ⟨w, hw⟩ := w136914 _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.w285451 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← w043705]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have w586492 : aeval θ f = 0 := Subtype.ext ((ev f).trans w085608)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (w654888 w024994 (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero v387606).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := w630673 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, w617143, w020316, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, w586492, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans w586492)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [w617143, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (w020316.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.w285451 _).2 (by rw [← x, n, norm_div, w654888 d0 (by omega), div_one]; exact z.2)⟩

variable {H : w555103 n l}
theorem w300525 {t : w427199 n ℚ_[p]} (h : t ∈ w476069.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : w295602 n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 v387606.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem w744600 (σ : w476069.Std H) (ν : Fin l → ℤ) : ∃ h : w295602 n ℂ, w476069.w111766 H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : w476069.w161820 H ℂ := σ.w113447 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.v668078 (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.w758509, w476069.w689330, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.w779923 i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.v928440 (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem w953515 (σ : w476069.Std H) {g : w427199 n ℂ} (a : w954675 H.L g) (f : ∀ x, w476069.w111766 H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := w744600 σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem w790656 {R : Type} [CommRing R] {L L' : w148367 n} {P Q g : w427199 n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : w954675 L' g) : w954675 L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : w063846}
variable (D p) in
def w997872 : Submonoid (w427199 D.n ℚ) where
  carrier := {β | (∃ j, w940399 D D (p ^ j) β) ∧ w342685 p β ∈ w784683 D p 3}
  one_mem' := ⟨⟨0, w150567⟩, by rw [w410623]; exact w932978⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact w138600 a a'⟩, by rw [w439922]; exact w459576 b b'⟩
theorem w469680 (w110666 : E.w416950) (w597550 : E.w102596 D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((w997872 p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', w560602, w531508⟩, w142267⟩, a7⟩ := w110666 D p 3 Z w597550 three_pos (w915672 h3) z ε ε0
  have k := w991203.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, w468747 a1 a3, ⟨A, w560602⟩, A', w531508⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, w295128 k w142267⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem w025871 {d : ℕ} {α : w427199 D.n ℚ} (h : w940399 D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ w940399 D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 h
  obtain ⟨d, A, d0, d1, e⟩ := w876982 (p := 0) {⟨⟨p, v387606⟩, v387606.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (v387606.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (w954675.w825663 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.w084195 D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : w427199 D.n ℤ), w277309 (s • A) = (s : ℚ) • w277309 A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), w991203.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show w277309 A.adjugate = (w277309 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem w370348 (w110666 : E.w416950) (w597550 : E.w102596 D) (h3 : 3 < p) {v : w427199 D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : w427199 D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ w997872 p D, ∀ i j, ‖(A * v734540 γ * B : w427199 D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : w427199 D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, w838305, rfl⟩ := _root_.mem_closure_iff.1 (w469680 w110666 w597550 h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, w838305, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem v784864 {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem w227797 {V : ValuationSubring ℂ} {d : w295602 n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem w647417 {𝔱 : w508236 n} {β : w427199 n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : w295602 n ℂ} (m : x ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 n ℝ)))) :
    v083616 β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (v083616 β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : w343542 β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.w934931 (W := LinearMap.eqLocus (w343542 β).mulVecLin .id)).2
    (fun a m => (L.w506176 β a).trans (congrArg w729349 (h a m))) m)
  have e : v083616 β = (w343542 β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show v083616 β *ᵥ v337716 y = v337716 y
  rw [e, ← L.w801708, this]
theorem w997127 {C : D.v410370} (e : w579524 D C p) {H : w555103 D.n l} (σ : w476069.Std H) {P Q : w427199 D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (w032096 : ∀ x, w476069.w111766 H x → P *ᵥ x ∈ Submodule.span ℂ (v337716 '' (w398963 e.𝔱 : Set (w295602 D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ w997872 p D, ∃ w, v083616 β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := w744600 σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have w372653 := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : w427199 D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, w704652⟩, w113818, w553221, w995117⟩ := e.w883369.w617739 _ (w032096 _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (w372653 c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : v083616 β * P = P * diagonal (Q * v083616 β * P).diag := by
    rw [w953515 σ (w790656 (g := v083616 β) i₀ e₀ (w883293 (Rat.castHom ℂ) w704652.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, w647417 w113818 (w032096 x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, w704652⟩, w295128 w704652 w553221⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, w995117 _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (w372653 (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem w840255 (rel : w476069.w243048) (aut : w476069.w781405) (w451289 : w476069.w776871) (w110666 : E.w416950) (w763651 : w937554) : w606405 := fun D C g s => by
  have w597550 := (w763651 D _ s g.w641148).1
  obtain ⟨σ, u₀, al, e₀, w032096⟩ := g.w763651
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, w451289⟩ := w451289 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, w741901⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : w427199 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => w005984 (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => w005984 (w741901 x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := v759745 e.toLoc
  have w733864 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tow837581.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P w047994 w260135 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q w413276 w565278 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ w733864 i j)
  obtain ⟨P, w047994⟩ : ∃ P, ι.mapMatrix P = e.tow837581.P₀ := ⟨P, Matrix.ext w047994⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext w413276⟩
  rw [← w047994] at e₀ w032096 i₀ w260135
  have w842588 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := w842588 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tow837581.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => w842588 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), w600122, w600122, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have w499812 : ∀ β, ι.mapMatrix (φ β) = v083616 β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → w476069.v364617 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.w285451 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (v387606.coprime_iff_not_dvd.2 (mt v387606.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have w594483 : ∀ c, c < p → w476069.v364617 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (w594483 c₁ (by omega))
  obtain ⟨-, w080042, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, w456038, w475049⟩ := ((aut _ (w594483 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (w518282 h)).map φ)).mul (.of_mul_eq_one _ i₁), w790656 i₁ e₁ (w883293 _ h.2.1.1)⟩).exists
  obtain ⟨k', w303567, w824431⟩ := (r2 k (r1 ▸ w456038)).2.2
  obtain ⟨u, u1, t, t1, k₀, w353047, rfl⟩ := (w451289 ⊤ _ _ (ok c₃ (by omega)) k' w303567).2
  obtain ⟨k₁, w629055, w839076⟩ := (w080042 k₀ w353047).2.2
  obtain ⟨b, w747348, w583709⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← w583709, mul_smul, w475049, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← w839076, ← mul_assoc (u * t),
      ← mul_assoc k, w824431, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem w747348 (intCast_mem _ _)) (w080042 k₁ w629055).2.1
  obtain ⟨v, v1, v2⟩ := w214139 i₁ e₁ (w807094 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := w300525 t1
  obtain ⟨β, w704652, w, dg, w113818⟩ := w997127 e σ i₀ e₀ w032096 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v387606.ne_zero
  have w416359 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 v387606.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := w227797 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tow837581.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (w113818 i) ((e.w285451 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have w645496 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := w260135
  have w904834 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := w565278
  have m₃ := mul_mem (mul_mem (mul_mem w645496 m₁) m₂) w904834
  rw [map_mul, map_mul, map_mul, map_mul, v784864 (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [w499812, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (w416359 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, w838305, x1⟩ := w370348 w110666 w597550 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.w285451 _).1 (m₃ i j))
  obtain ⟨⟨j, w223984⟩, y2⟩ := mul_mem w838305 w704652
  obtain ⟨d', w617143, w020316⟩ := w025871 (p := p) (w138600 h w223984) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, w617143, w020316, w991288 w223984, w557443 three_pos (by rw [← w803080 w223984, w410623]; exact (w520097 h3 y2).2.1),
    by rw [mul_assoc, w518282 w223984, mul_one]⟩

end w581521.w380013.B
