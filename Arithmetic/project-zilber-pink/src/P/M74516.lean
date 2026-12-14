import P.M62117
import P.M99616
import P.M79667
import P.M99347

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w749787
open w581521 w581521.w063846 Matrix Complex w581521.L w581521.w926680 w581521.w926680.U w581521.w569026.w544176 Submodule
open Module.End (eigenspace mem_eigenspace_iff)
open scoped w581521.N.w931005
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}

theorem v343061 {m : ℕ} (S : Subfield ℂ) (ρ : w295602 H.n ℂ →ₗ[ℂ] w427199 m ℂ) (h : ∀ u v, ρ (ad H.L ℂ u *ᵥ v) = ρ u * ρ v - ρ v * ρ u) {y : w295602 H.n ℂ}
    (c : ad H.L ℂ y ^ 3 = -ad H.L ℂ y) : (ρ y * ρ y).trace ∈ S := by
  have ev : ∀ μ v, v ≠ 0 → ρ y *ᵥ v = μ • v → I * μ ∈ S := fun μ v v0 e => by
    let W := ⨆ ν ∈ {ν | I * (ν - μ) ∈ S}, eigenspace (ρ y).mulVecLin ν
    have m : ∀ ν w, I * (ν - μ) ∈ S → ρ y *ᵥ w = ν • w → w ∈ W := fun ν w a b =>
      mem_iSup_of_mem ν (mem_iSup_of_mem a (mem_eigenspace_iff.2 b))
    obtain ⟨P, p1, p2⟩ := proj W
    have pp : P * P = P := by simpa using p2 1 fun _ k => by rwa [one_mulVec]
    have sh : ∀ x a, I * a ∈ S → ad H.L ℂ y *ᵥ x = a • x → P * ρ x * P = ρ x * P := fun x a s k => p2 _ fun w u =>
      (iSup₂_le fun ν n w u => m (ν + a) (ρ x *ᵥ w) (by rw [add_sub_right_comm, mul_add]; exact add_mem n s) (by
        have := h y x
        rw [k, map_smul, eq_sub_iff_add_eq] at this
        rw [mulVec_mulVec, ← this, add_mulVec, smul_mulVec, ← mulVec_mulVec, show ρ y *ᵥ w = ν • w from mem_eigenspace_iff.1 u,
          mulVec_smul, add_smul, add_comm]) : W ≤ W.comap (ρ x).mulVecLin) u
    have st : ∀ x, P * ρ x * P = ρ x * P := fun x => by
      have k := congrArg (· *ᵥ x) c
      simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at k
      have s : ∀ a : ℂ, a * a = -1 → I * a ∈ S → _ := fun a q s => sh (ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x + a • ad H.L ℂ y *ᵥ x) a s (by
        rw [mulVec_add, k, mulVec_smul, smul_add, smul_smul, q, neg_one_smul, add_comm])
      have s0 := sh (x + ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x) 0 (by simp) (by rw [mulVec_add, k, add_neg_cancel, zero_smul])
      have s1 := s I I_mul_I (by simp)
      have s2 := s (-I) (by simp) (by simp)
      simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at s0 s1 s2
      linear_combination (norm := module) s0 - (2⁻¹ : ℂ) • s1 - (2⁻¹ : ℂ) • s2
    have t0 : (ρ y * P).trace = 0 := w323419 ((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ρ)) (fun u v => by
      change trace (ρ _ * P) = 0
      rw [h, sub_mul, trace_sub, mul_assoc, mul_assoc, ← st v, ← st u, mul_assoc P, mul_assoc P, ← mul_assoc, ← mul_assoc (ρ v),
        trace_mul_comm, sub_self]) y
    have t1 : P.trace = Module.finrank ℂ W := (trace_toLin'_eq P).symm.trans (LinearMap.IsProj.trace
      ⟨fun x => (p1 _).1 ((mulVec_mulVec ..).trans (congrArg (· *ᵥ x) pp)), fun x k => (p1 x).2 k⟩)
    have t2 : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, m μ v (by simp) e⟩, fun k => v0 (congrArg Subtype.val k)⟩).ne'
    have w823203 : (ρ y * P - μ • P).trace ∈ S.toAddSubgroup.comap (AddMonoidHom.mulLeft I) := by
      rw [trace_eq_sum_roots_charpoly]
      refine multiset_sum_mem _ fun ν k => by_contra fun n => ?_
      obtain ⟨w, w579066, k⟩ := v485831.1 k
      have n0 : ν ≠ 0 := fun z => n (z ▸ zero_mem _)
      have f : P *ᵥ w = w := smul_right_injective _ n0 (show ν • _ = ν • _ by
        rw [← mulVec_smul, ← k, mulVec_mulVec, mul_sub, ← mul_assoc, st, mul_smul_comm, pp])
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, f, sub_eq_iff_eq_add, ← add_smul] at k
      exact w579066 (disjoint_def.1 ((Module.End.eigenspaces_iSupIndep (ρ y).mulVecLin).disjoint_biSup (x := ν + μ)
        (y := {ν | I * (ν - μ) ∈ S}) fun z => n (by simpa using z)) w (mem_eigenspace_iff.2 k) ((p1 w).1 f))
    rw [trace_sub, t0, trace_smul, t1] at w823203
    have := S.div_mem (neg_mem (show I * _ ∈ S from w823203)) (natCast_mem S (Module.finrank ℂ W))
    rwa [zero_sub, mul_neg, neg_neg, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ t2] at this
  rw [trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun ν k => ?_
  obtain ⟨w, w579066, k⟩ := v485831.1 k
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self ν
  have : I * s ∈ S := by
    by_cases z : ρ y *ᵥ w + s • w = 0
    · simpa using ev (-s) w w579066 (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z)
    · exact ev s _ z (by rw [mulVec_add, mulVec_mulVec, k, mulVec_smul, smul_add, smul_smul, add_comm])
  rw [show s * s = -(I * s * (I * s)) by linear_combination s * s * I_mul_I]
  exact neg_mem (mul_mem this this)
theorem w617307 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) {y : w295602 H.n ℝ} (c : ad H.L ℝ y ^ 3 = -ad H.L ℝ y) :
    ∃ q : ℚ, (w343542 φ *ᵥ y) ⬝ᵥ w825663 D.L ℝ *ᵥ w343542 φ *ᵥ y = q := by
  have hc : ∀ Z, ad D.L ℂ ((w343542 φ).map ofReal *ᵥ Z) * (w343542 φ).map ofReal = (w343542 φ).map ofReal * ad H.L ℂ Z := fun Z => by
    obtain ⟨u, v, rfl⟩ := w883369 Z
    have r : ∀ x, ad D.L ℂ (v337716 (w343542 φ *ᵥ x)) * (w343542 φ).map ofReal = (w343542 φ).map ofReal * ad H.L ℂ (v337716 x) :=
      fun x => by rw [w108612, w108612, ← w709852, ← w709852, v451631 a]
    rw [mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, ← w801708, ← w801708]
    exact w190283 (r u) (w102928 I (r v))
  obtain ⟨q, e⟩ := v343061 (Rat.castHom ℂ).fieldRange (w447472 D.L ℂ ∘ₗ ((w343542 φ).map ofReal).mulVecLin) (fun u v =>
    (congrArg (ad D.L ℂ) (w555077 (hc u) v).symm).trans (w343292 _ _)) (y := v337716 y) (by
      rw [w108612]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans ((congrArg _ c).trans (map_neg ofRealHom.mapMatrix _)))
  refine ⟨q, ofReal_injective ?_⟩
  change (q : ℂ) = (ad D.L ℂ (_ *ᵥ _) * ad D.L ℂ (_ *ᵥ _)).trace at e
  rw [w891079, ofReal_ratCast, e, ← w801708, w108612, ← w709852]
  simp [trace]
theorem w529163 : w849801 := fun H D φ s a => by
  have u := (w084195 (R := ℚ) H.mem).isUnit
  obtain ⟨ω, e⟩ : ∃ ω, w581521.w825663 H.L ℚ * ω = φᵀ * w581521.w825663 D.L ℚ * φ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have w : ω ∈ w581521.W.w137743 H := fun z => ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, e, ← neg_inj, ← neg_mul (_ * _) ω, ← w003932, mul_assoc _ _ ω, e, Matrix.mul_assoc _ φ, a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, a, transpose_mul, Matrix.mul_assoc φᵀ,
      Matrix.mul_assoc φᵀ _ᵀ, w003932, Matrix.mul_neg, Matrix.neg_mul])
  obtain ⟨r, f, p, f1, -⟩ := w581521.w926680.A.w686778 H
  obtain ⟨i, n⟩ : ∃ i, f i *ᵥ H.y₀ ≠ 0 := by_contra fun k => s.1 (by
    rw [← one_mulVec H.y₀, ← f1, sum_mulVec]; exact Finset.sum_eq_zero fun i _ => by_contra fun n => k ⟨i, n⟩)
  obtain ⟨c, hc⟩ := (p i).2.2.2 _ (w569026.w708367.w234448 w)
  have w246440 : ad H.L ℝ (f i *ᵥ H.y₀) ^ 3 = -ad H.L ℝ (f i *ᵥ H.y₀) := by
    rw [(p i).1.ad, Commute.mul_pow ((p i).1 _).symm, H.mem.1, pow_three, (p i).2.1, (p i).2.1, mul_neg]
  have w450000 := (w130284 w964983.P.w350410).v308542 n
  rw [w569026.w449706.w139089 (show ad H.L ℝ H.y₀ *ᵥ _ = 0 by rw [mulVec_mulVec, (p i).1, ← mulVec_mulVec, w567354, mulVec_zero])] at w450000
  replace hc : w343542 ω *ᵥ f i *ᵥ H.y₀ = c • f i *ᵥ H.y₀ := by rw [mulVec_mulVec, hc, smul_mulVec]
  generalize f i *ᵥ H.y₀ = y at n w246440 w450000 hc
  obtain ⟨q, h⟩ := w617307 a w246440
  obtain ⟨q', h'⟩ := w617307 (φ := (1 : w427199 H.n ℚ)) (fun x => by simp) w246440
  rw [w261683, one_mulVec] at h'
  replace h : y ⬝ᵥ ((w343542 φ)ᵀ * w581521.w825663 D.L ℝ * w343542 φ) *ᵥ y = q := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose, h]
  rw [← w569026.w449706.w219879, show (w343542 φ)ᵀ = w343542 φᵀ from rfl, ← w932100,
    ← w932100, ← e, w932100, w569026.w449706.w219879, ← mulVec_mulVec, hc, mulVec_smul, dotProduct_smul, h'] at h
  obtain rfl : c = (q / q' : ℚ) := by
    rw [Rat.cast_div]; exact eq_div_of_mul_eq (h' ▸ neg_ne_zero.1 w450000.ne') h
  refine ⟨q / q', ?_⟩
  rw [← e, show ω = (q / q') • 1 from sub_eq_zero.1 (by_contra fun z => n (Top.w782741.w287734 (LinearMap.ker_eq_bot.2 (w569026.w449706.w084680 s
    (w569026.w449706.w042137 w fun x => by simp) z)) (show w343542 _ *ᵥ y = w343542 _ *ᵥ 0 by
      rw [sub_eq_add_neg, ← neg_smul, w569026.w449706.w283705, w569026.w449706.w088065, w261683, add_mulVec, hc, smul_mulVec, one_mulVec, mulVec_zero,
        Rat.cast_neg, neg_smul, add_neg_cancel]))), mul_smul_comm, mul_one]

end w399838.w561525.w749787
