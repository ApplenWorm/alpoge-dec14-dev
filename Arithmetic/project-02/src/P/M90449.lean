import P.M18618

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

namespace w530675

variable {p : ℕ} [Fact p.Prime]

theorem w698487 {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : v608917 p) {M : Matrix σ 𝒜 (v608917 p)} (hM : w012146 M) :
    w012146 (w771942 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold w012146 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → w080701.w702044 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w771942, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem w205372 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* v608917 p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (w025540 top bot (fun _ => c) w α l)) =
      w771942 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [w025540, w771942, map_add, map_sum, apply_ite f, map_mul]

end w530675

theorem w611968 : w310130 := by
  intro w869096 w694869 w388331 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (w869096 S).mono ((w869096 S).and hrep (w388331 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, w573381⟩, w929644, hunit, w418967⟩
  have w702338 : w012146 (w771942 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    w530675.w698487 hinj _ hfr
  have w511102 : w999350 P (w025540 top bot (fun _ => s) w) := by
    unfold w999350
    rw [w530675.w205372]
    exact w702338
  refine ⟨w511102, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (v608917 P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.v163401 P).M.F := fun v => S.ξ P.1 E (w771942 top bot ((N v : ℤ) : v608917 P.1) M) a with w964859
  set Y := S.ξ P.1 E (w771942 top bot (P.2 s) M) a with w474468
  have hy : ∀ v, S.v749107 (w025540 top bot (fun _ => (N v : A.v129527)) w) a P E = y v := fun v => by
    simp only [w964859, v501792.v749107, w530675.w205372, map_intCast, hM]
  have hY : S.v749107 (w025540 top bot (fun _ => s) w) a P E = Y := by
    simp only [w474468, v501792.v749107, w530675.w205372, hM]
  have w245841 : S.v749107 (w025540 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [w474468, v501792.v749107, w530675.w205372, hM]
    exact cont.w515110.smul _ _ _ _ hU w702338
  set r := w113447 S a 0 with w125413
  have w981415 : w225675 Y = r := hY ▸ ((w694869 S P _ E hP w511102 hU).metric a a).2.1
  have hny : ∀ v, w225675 (y v) = r := fun v => hy v ▸ ((w694869 S P _ E hP (w573381 v).1 hU).metric a a).2.1
  have w143865 : w225675 (S.ξ P.1 E M a) = r := ((w694869 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.w420401 P (z v)) (y v) ≤ e := fun v => hy v ▸ (w573381 v).2 E hE
  have w645393 : Function.Injective fun v => w910115 (N v : ZMod P.1) := w550942.w001125.comp w929644
  have w994276 := (w603710 (A.v163401 P).mass P.1 w645393 (fun v => A.w420401 P (z v)) y (w356867 (P.2 s))).1
  have w945234 := (w603710 (A.v163401 P).mass P.1 w645393 y y (w356867 (P.2 s))).2
  set h := v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) y (w356867 (P.2 s)) with hh
  have w459568 := cont.w482450 E M a top bot k N y (P.2 s) hU hfr hinj hint w929644 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (w771942 top bot (N v : v608917 P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, w143865, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w459568
  have hip : k * r ^ 2 - μ ≤ w530770 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have w240097 : w225675 h ≤ k * r := w945234.trans_eq (by simp [hny])
  have w965006 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [w903466.v758105, w903466.w889675, w903466.w659468, w981415, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (w603083 h) w240097 2
    nlinarith
  have hsum : ∑ v, dist (A.w420401 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [w245841]
  calc dist (A.w420401 P (C.v892529 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.w420401 P (C.v892529 s)) (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v))
          (w356867 (P.2 s))) +
        dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v)) (w356867 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end w439130.w906888.w682013
