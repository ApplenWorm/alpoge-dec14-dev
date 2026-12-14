import P.M06872
import P.M70462
import P.M89270
import P.M72725
import P.M32809
import P.M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.v747052
open Matrix Finset NormedSpace Filter Topology
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w739545 w748115 w213904)
open w926680 (w770535 w277309 w300119 w704127 w783655)
open w926680.A
variable {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z A B : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {g h : w427199 D.n ℝ} {x y : w295602 D.n ℝ}
open w569026.w708367
theorem w490704 : w609288 := by
  intro _ _ w991054 _ w377640 w857745 n m
  obtain ⟨c, hc⟩ := w913138 w991054 w377640 n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, w603763⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, w137746, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have w662402 := fun b => w647272 (x := b) (R := w041377.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.w499190 3, ∃ G, Lift ρ ψ a (w041377 γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (w892023 ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (w892023 ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, w780697⟩ := ((L.w229411 D 3).1 γ).1 u
    choose C hC using w780697
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := w141235 p _ (w857745 D (w277309 γ) 1 R.cut.1 ((L.w229411 D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [w277309, e1, k]))
    rw [show w093127 (w277309 γ) = w041377 γ.1 from w280287 _] at v
    have := w555748 (k := 1) (r := 3) (d := d) (j := m * m + 1) v (w890894 p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, w892976, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨w141235 p, fun x => w366948 p R.cut.2.1 w603763, fun B α j ⟨u1, w780697, w991243⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := w141235 p _ w780697
    obtain ⟨w674330, w399631, -⟩ := w890894 p v
    obtain ⟨k, w450000, w456038, w475049⟩ := w528726 w991243
    obtain ⟨r, w575353, r1, r2⟩ := w459611.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, w694113⟩ := p.inv j
    have w986238 : Commute (w093127 (e j)) (w093127 a) := Commute.map e2.symm w735801
    have hm : Δ.natAbs • r • w093127 (e j) ∈ Submodule.span ℤ (w892023 ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (w986238.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (w662402 _ (W.mem i).2.1)
      rw [← h, w812610, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, w747348, w583709⟩ := w555748 (k := k) (r := 1) (d := d) v w674330 (.inr rfl) (fun v => let ⟨y, h⟩ := w475049 v; ⟨y - v, by
      rw [w529007, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← w210580, ← h]
      exact funext fun i => by simp [w729349, w684624]⟩) (Δ.natAbs • r • w093127 (e j)) (j := m * m + 1) hm
    have w462446 : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * w093127 (e j) * A⁻¹) ∈ Submodule.span ℤ (w892023 ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ w583709) (add_mem hm (nsmul_mem w747348 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have w314287 : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have w966260 : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at w462446 w314287 w966260
    obtain ⟨Y, hY⟩ := w662402 _ w462446
    have w033666 : w093127 ((N : ℚ)⁻¹ • w692049.w277309 Y) = A * w093127 (e j) * A⁻¹ := by
      rw [w364151, map_smul, ← w364151, w280287, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 w314287.ne')]
    have w574061 := (congrArg (· * A) w033666).trans ((mul_assoc _ _ _).trans ((congrArg _ w674330).trans (mul_one _)))
    refine ⟨_, ⟨A, v, w574061⟩, w459611.2 ⟨N, w314287, w966260, w033666 ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨w630743, w367541, -⟩ := w890894 p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul w735801 (w277309 γ) α).trans (congrArg (· * w093127 α) (w280287 γ.1)))).mpr
      (v438869 g1 v), ?_⟩
    let C := fun b => Commute b (w093127 a) ∧ ∀ x, t j *ᵥ x = x → Commute b (v647467 ρ (w729349 (α *ᵥ x)))
    have w321856 : ∀ {G G' u v : w427199 m ℝ} (i : G' * G = 1), G * u = v * G → w391106 i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, w391106 w674330 (v647467 ρ (w729349 x)) = v647467 ρ (w729349 (α *ᵥ x)) := fun x => w321856 w674330 (w529007 α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (w391106 w674330 (w093127 (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', w391106 w674330 b' = b := ⟨A⁻¹ * (b * A), w321856 w674330 (by rw [← mul_assoc, w399631, one_mul])⟩
      have w842588 : Function.Injective (w391106 w674330) := fun x y h => (IsUnit.of_mul_eq_one _ w399631).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ w674330).mul_right_cancel h)
      refine Commute.map (w921571 (W := LinearMap.eqLocus (.mulRight ℝ (w093127 (e j))) (.mulLeft ℝ (w093127 (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.w481399 j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) w735801) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map w842588 ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map w842588 ?_⟩))) _
      exacts [(congrArg _ (w321856 w674330 v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (w894227 x)).trans (c0 x))).mpr (k.2 x u)]
    have w731638 : w277309 γ * w277309 γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := w439204 u1
    have := w221963 w662402 (w391106 w630743) g2 w314287 w462446 ((map_mul (w391106 w674330) _ _).symm.trans (congrArg _ ((map_mul w735801 _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (w321856 w674330 v.2.1)).mp (w986238.map (w391106 w674330)), fun x u => (congrArg _ ((congrArg _ (w894227 x)).trans (c0 x))).mp
            ((Commute.map ((w694113 x).1 u).symm w735801).map (w391106 w674330))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (w321856 w630743 g1.2.1)).mp (ih.1.map (w391106 w630743)), fun x u => (congrArg _ (w321856 w630743 ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * w277309 γ⁻¹ * α) *ᵥ x) ?_).map (w391106 w630743))⟩
          · rw [← w280287, w529007, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => v647467 ρ (w729349 (b *ᵥ x)) * G) ((congrArg (· * α) w731638).trans (one_mul α))
          · have := congrArg (α⁻¹ * w277309 γ⁻¹ * · * w277309 γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (w277309 γ⁻¹) (w277309 γ), ← mul_assoc (w277309 γ) (w277309 γ⁻¹), ← mul_assoc α⁻¹ α, w731638, mul_eq_one_comm.1 w731638,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← w574061, w033666, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ w630743).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨w630743, w367541, w030712⟩ := w890894 p g1
  have w468464 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : w427199 m ℚ}, Commute (w093127 b) (w093127 c) → b * c = c * b := Commute.of_map w823840
  obtain ⟨κ, ⟨A, hA⟩, w450000, w456038, w475049⟩ := v576431 w468464 (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i w367541 g1.2.1 w030712
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (w647272 (R := Subring.centralizer {w093127 a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (w220290 p _).symm.smul_right _]) u) _ rfl).symm, w662402 b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (w662402 b u) (nsmul_mem (w662402 b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← w280287] at h n ⊢
      exact (w397363 p.cm.2.2.2.1 (R.w051283 _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (w126567 (ρ := ρ) k ▸ w220290 p _)).symm)
        fun z => n (z ▸ map_zero w735801)).map w735801) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (w684624 v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (w684624 v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (w684624 v) s b).symm⟩
      refine (w555515 p w603763 R.w051283 _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := w684624 u))
        have := h (w093127 b) (Commute.map (m a rfl).symm w735801)
        rw [show (fun i => (v i : ℝ)) = w729349 (w684624 v) from funext fun _ => (Rat.cast_intCast _).symm, w529007, show b *ᵥ w684624 v = w684624 u from e,
          show w729349 (w684624 u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : w684624 v = 0) i)
  have a1 : w692049.w277309 A * a = a * w692049.w277309 A := cm (by rw [w280287, hA]; exact Commute.mul_left g1.2.1 (w456038 _ (.refl _)).symm)
  have a2 : ∀ x, w093127 (w692049.w277309 A) * v647467 ρ x = v647467 ρ (w041377 γ.1 *ᵥ x) * w093127 (w692049.w277309 A) := fun x => by
    rw [w280287, hA, mul_assoc, ← (w456038 _ (w220290 p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := w692049.w277309 A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', w692049.w277309 A * s = s' * w692049.w277309 A → ∀ x ∈ LinearMap.ker (w692049.w277309 A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (w692049.w277309 A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (w555515 p w603763 R.w051283 _ (st a a a1) fun k => st _ (∑ l, (w277309 γ *ᵥ Pi.single k 1) l • ρ l) (w823840 ?_)).elim (fun z => v0 (z.le v1))
      fun z => w450000 ((IsUnit.of_mul_eq_one _ w367541).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← w364151, ← w364151, ← w364151, w894227, ← w126567, a2, ← w529007, show w093127 (w277309 γ) = w041377 γ.1 from w280287 _,
        show w729349 (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [w729349, h]]
    · rw [← hA, ← w280287, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), w364151, map_zero]
  have w514551 : w093127 ψ * w093127 ψ⁻¹ = 1 := (map_mul w735801 _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have w532452 := L.w755093 ((Real.pi / 2) • w269734 ρ z x)
  have := (w088935 (y := exp (-((Real.pi / 2) • w269734 ρ z x)) * (w093127 ψ⁻¹ * (κᵀ * w093127 ψ)) * w961203 ρ z x) i (by
    simp only [← w137746, ← mul_assoc, mul_assoc (w093127 ψ) _ (exp _), w532452, w514551, mul_one, one_mul]) w468464 w475049).trans
      (w487574 w468464 (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (w456038 _ (w175835 p (.refl _) (w220290 p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, w532452, one_mul,
    ← g1.1] at this
  rw [show ∀ b : w427199 m ℚ, (b.trace : ℝ) = (w735801 b).trace from fun b => by simp [w735801, trace], map_mul, map_mul, map_mul, w473332, ← w364151 (w692049.w277309 A),
    w280287, hA]
  simpa only [transpose_mul, mul_assoc, w364151, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end w581521.w569026.v747052
