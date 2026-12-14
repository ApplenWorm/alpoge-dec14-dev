import P.M94277
import P.M96474

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w612911
open Matrix IsUltrametricDist w581521.E.w590302 w581521.L

theorem w067874 {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem w628094 {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := w067874 Λ
  obtain ⟨Q, q⟩ := w067874 Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, w277002, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem w697811 {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem w881442 {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact w697811 (w697811 p q) ((norm_mul_le _ _).trans ((mul_le_mul (w697811 (p.trans l) p') (w697811 (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : w148367 n} {T : w427199 n ℚ_[l]}
theorem w676138 (N : w579530 n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] w295602 n ℚ_[l]),
    d < Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ w383115 l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : w579530 n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (v952861 (l := l) C (pow_pos (w575353 (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ w702372), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem w890725 (hT : w954675 L T) {y : w295602 n ℚ_[l]} (h : ‖y‖ ≤ w383115 l ^ 2) (f : T *ᵥ y = y) : w490593 L (w238219 (ad L _ y)) ∧
    (w238219 (ad L _ y))⁻¹ = w238219 (-ad L _ y) ∧ w238219 (ad L _ y) * w238219 (-ad L _ y) = 1 ∧ Commute (w238219 (ad L _ y)) T :=
  have k := (w799097 L y).trans h
  have a := w262883 L k fun x => (w343292 y x).symm
  ⟨a.1, a.2, w249696 k, w968511 k ((hT y).trans (by rw [f])).symm⟩

theorem w221819 : w744272 := by
  classical
  intro n L l _ 𝔥 T ⟨J, w513829⟩ hT _ hh ha
  obtain ⟨d, β, hd, w747348, w583709⟩ := w676138 _ (w470517 L hT hh) ha
  obtain ⟨K, K1, A⟩ := w628094 (w447472 L ℚ_[l] ∘ₗ β.coprod (w831843 L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      w447472 L _ ∘ₗ w105019 (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := w492796 w513829 (δ := D) (w608183.w421579.v957874 _ (by simp [w611040]) (fun x y p q => by
      rw [mulVec_add, w512220, w512220, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := w304938 w513829 (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := w583709 y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (w747348 t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := w894172 (l := l)
  have p1 := (w067533 (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = w383115 l ^ 2 * w383115 l := ⟨w383115 l ^ 2 * w383115 l / K / K, by positivity, by field_simp⟩
  have p2 : w383115 l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ w383115 l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have w320200 {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ w383115 l ^ 2 := (w747348 t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have w081949 {t t' τ} (w565506 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖w238219 (-ad L _ (β t')) * w238219 (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (w799097 L _).trans ((w747348 (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := w508480 (mul_le_of_le_one_right (by positivity) w565506) ((w799097 L _).trans ((w747348 t').2.trans (by gcongr)))
      ((w799097 L _).trans ((w747348 t).2.trans (by gcongr)))
    rw [← w550753, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : w954675 L g) (g2 : Commute g T) (w731638 : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ w954675 L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ w383115 l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = w238219 (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using w731638, w374459, by simp, by simp [w611040, w161491]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, w617143, w020316, w209388, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < w383115 l ^ m * δ₀ := by positivity
      have w930011 : K * (w383115 l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize w383115 l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, w247127, w187560⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, w850106 : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left w209388 (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ w383115 l ^ 2 * (w383115 l * δ) := le_of_eq (by linear_combination δ * d1)
      have w570428 := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have w074350 : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have w809400 : w383115 l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := w697811 t1 (s1.trans w930011)
      have w392929 := w850106.trans (w930011.trans d2)
      have w705478 := (w799097 L w).trans w850106
      obtain ⟨x1, -, -, w838305⟩ := w890725 hT.2 (w320200 (t1.trans (d2.trans p2))) (w747348 t).1
      obtain ⟨w223984, -, w501625, y2⟩ := w890725 hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ w320200 (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (w747348 _).1])
      obtain ⟨u1, -, w991243, w780697⟩ := w890725 hT.2 (y := -w) (norm_neg w ▸ w392929) (by rw [mulVec_neg]; exact congrArg _ w187560)
      rw [w846479] at w223984 y2 w501625 u1 w780697 w991243
      rw [neg_neg] at w501625 w991243
      obtain ⟨c1, c2⟩ := w081949 (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, w238219 (-ad L _ (β (t + s))) * w238219 (ad L _ (β t)) * z * w238219 (-ad L _ w), w238219 (ad L _ w) * h, t2,
        ((w954675.mul w223984.1.2 x1.1.2).mul w617143).mul u1.1.2, ((y2.mul_left w838305).mul_left w020316).mul_left w780697, ?_,
        (w110838 (w669942 (w705478.trans (w930011.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ w383115 l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ w074350.trans w570428))
        · have := w881442 w809400 (w074350.trans w570428) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans w570428)) k (c1.trans s1)
            ((w799097 L _).trans (w697811 ((w747348 s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) w850106))
          rw [← w512220, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using w881442 w809400 (w074350.trans w570428) this ((w880852 (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ w705478.trans (w930011.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) w705478).trans (w074350.trans n1))) w705478 (norm_neg (ad L _ w) ▸ w705478)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, w550753, sub_mul z, w617143]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((w799097 L _).trans ((w945329 _ _).trans (by simpa [Pi.norm_single] using w209388)))
            (w209388.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(w020316.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine w952465 (w705478.trans (w930011.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [w605519]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w247127 v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 w501625, one_mul, mul_assoc _ _ (w238219 (ad L _ w)), w991243, mul_one, e]
  obtain ⟨s₀, s1, s2, w624511⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : w427199 n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | w490593 L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((w968726 zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * w238219 (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, w991243⟩ := Set.mem_iUnion₂.1 (w624511 ⟨g1, g2⟩)
  obtain ⟨u1, w780697⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have w801816 := (w968726 zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, w209388, h1, h2, e⟩ := I (u⁻¹ * g) ((w954675.v308409 u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) w780697) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (w110838 w801816 _).trans (mem_ball_iff_norm.1 w991243).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace w209388 := w209388.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ w383115 l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, w427738 (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => w103792 _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ w383115 l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, w838305, -, -⟩ := w890725 hT.2 (w320200 a2) (w747348 _).1
  obtain ⟨c1, c2⟩ := w081949 le_rfl t1 a2
  have o {y : w427199 n ℚ_[l]} (h : ‖y - 1‖ ≤ w383115 l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ w697811 (h.trans (pow_le_one₀ p0.le p1)) w374459
  have w915672 := w697811 (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at w915672
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, w954675.mul u1.1.2 x1.1.2⟩, (w968726 zero_le_one).1 ((w110838 ((w968726 zero_le_one).2 u1.2.1) _).trans ((w968726 zero_le_one).2 x1.2.1)),
      (w968726 zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (w962180 w801816 _).trans ((w968726 zero_le_one).2 x1.2.2)
  · rw [w838305, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact w977051 (o w915672) ((w962180 h1 z).trans (o w209388)) (w541581 _ w915672) (w977051 (o w209388) h1 (w541581 _ w209388) (w465226 _ _ h2))

theorem w361913 : w008321 := w879594 w221819
end w581521.w209888.w612911
