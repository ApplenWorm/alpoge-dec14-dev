import P.M16471

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix Complex w581521 w581521.L Set Filter Topology
open w228282 (v708981)
variable {n m : ℕ} {D : w194980 n} {y y₀ : w295602 n ℝ} {ξ δ : w295602 n ℂ}

def w811879 : Prop := ∀ n (D : w194980 n) y₀, v229830 D y₀ → ∃ (O : Set (w295602 n ℂ)) (Ψ : w295602 n ℂ → w295602 n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ w062698 D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ w686899 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = w539019 D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem w618743 (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem w884019 (c : ℂ) {f : E → w295602 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  w618743 ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem w439844 (A : Matrix (Fin m) (Fin n) ℂ) {f : E → w295602 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  w618743 (A.mulVecLin.restrictScalars ℝ) h
theorem w473674 {f g : E → w295602 n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (w618743 ((entryLinearMap ℂ ℂ i j ∘ₗ w447472 D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem w498219 {k : E → w427199 n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : w427199 n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem w981162 {L : w148367 n} {b : w295602 n ℝ} (h : b ∈ w283160 L y) : AnalyticAt ℝ (w353116 L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => w618743 (entryLinearMap ℝ ℝ p q ∘ₗ w447472 L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (w498219 (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (w581412 h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : w427199 n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem w161806 {L : w148367 n} (e : ad L ℂ (v337716 y) *ᵥ ξ = -I • ξ) : w728383 L y (reLm ∘ ξ) ∧ Lie.w596062 L y (reLm ∘ ξ) = ξ := by
  rw [w108612] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (w355267 reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (w355267 imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨w936305.2 (by rw [a, b]), by rw [Lie.w596062, Lie.w059037, a, ← w995578]⟩
theorem w357749 (α : Matrix (Fin m) (Fin n) ℚ) (y : w295602 n ℝ) : w246276 ℂ α *ᵥ v337716 y = v337716 (w246276 ℝ α *ᵥ y) := by
  rw [← w344000, ← w310194 ofRealHom]; rfl
namespace v393366
variable {L' : w148367 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : v393366 D L' α β) (h : v229830 D y₀)
include A
theorem v104270 (y : w295602 n ℝ) : w246276 ℂ α *ᵥ m₀ D y = -I • v337716 (w246276 ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.w661122, w357749, smul_zero, sub_zero]
theorem w648953 (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (v337716 (w246276 ℝ α *ᵥ y)) *ᵥ w246276 ℂ α *ᵥ ξ = -I • w246276 ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • w246276 ℂ α *ᵥ x) e
  simpa [A.w198630, A.v104270, w758509, w846479, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem w104814 (d0 : δ ∈ G D ℂ 0) (q : w246276 ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, w246276 ℝ α *ᵥ z = 0 → v337716 z ⬝ᵥ w825663 D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  w325211 fun f => by
    have a : w246276 ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← w355267, show v708981 (w246276 ℝ α) = w246276 ℂ α from w310194 ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, w246276 ℝ α *ᵥ z = 0 → z ⬝ᵥ w825663 D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← w355267, ← f.map_zero, ← p z u v, w325980]
      simp [dotProduct, v337716, v708981, ← real_smul]
    exact A.w684624 h (w846690 f d0) a (b _ w579066 A.w661122) (b _ (w846690 f d0) a)
theorem w744651 (hy : y ∈ w686899 D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (w246276 ℂ α *ᵥ ξ) ∈ w283160 L' (w246276 ℝ α *ᵥ y₀))
    (q : w246276 ℝ α *ᵥ y = w353116 L' (w246276 ℝ α *ᵥ y₀) (reLm ∘ (w246276 ℂ α *ᵥ ξ))) : w062698 D (m₀ D y₀) ξ (m₀ D y) := by
  have a := w338475 (w686899.v451400 hy)
  have k := sub_mem a (add_mem (w338475 h) x0)
  refine sub_eq_zero.1 (A.w104814 h (sub_mem (w340815 a k) k) ?_ fun z z0 w617143 => ?_)
  · have := w004776 (D := ⟨m, L', _, A.w715738 h⟩) (A.w715738 h) b
    rw [← q, (w161806 (A.w648953 e)).2, w063846.w046811] at this
    rw [mulVec_sub, A.w198630, show w246276 ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (v337716 (w246276 ℝ α *ᵥ y) - (v337716 (w246276 ℝ α *ᵥ y₀) + I • w246276 ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.v104270, A.v104270, smul_sub, smul_add, smul_smul]; simp, A.v104270, w758509, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, v337716 z ⬝ᵥ w825663 D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← w519622, w605519, (A.w708359 (v801397 z0)).1 (by rw [w357749, w617143, w041534]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • v337716 (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show v337716 (y - y₀) = v337716 y - v337716 y₀ from map_sub (w228811 n) _ _]; module, mulVec_add, dotProduct_add, c _ (w338475 h),
      mulVec_smul, dotProduct_smul, ← LT.A.w990561, (A.w265582 h hy).2 z z0 w617143]
    simp
theorem w404988 : ∃ γ : w295602 m ℝ →ₗ[ℝ] w295602 n ℝ, ∀ y ∈ w686899 D y₀, y₀ + γ (w246276 ℝ α *ᵥ y - w246276 ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (w295602 n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, w246276 ℝ α *ᵥ z = 0 → z ⬝ᵥ w825663 D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((w246276 ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.w684624 h d.2.1 q (d.2.2 _ w579066 A.w661122) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (w686899.v451400 q).1 h.1, (A.w265582 h q).2⟩)⟩
end v393366
def lift (D : w194980 n) (y : w295602 n ℝ) (ξ : w295602 n ℂ) : w295602 n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ w047994 D ℂ *ᵥ ξ)
  w539019 D y v (w260135 D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (v337716 v) *ᵥ w047994 D ℂ *ᵥ ξ)
theorem w345266 {f : w295602 n ℂ → w295602 n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (w884019 _ (w618743 (w228811 n) h)).fun_sub analyticAt_const
  have b := w439844 (w047994 D ℂ) (analyticAt_id (z := ξ))
  have c := w618743 (w228811 n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (w473674 (D := D) a b)
  have d := (a.fun_add (w473674 (D := D) c a)).fun_add (w884019 2⁻¹ (w473674 (D := D) c (w473674 (D := D) c a)))
  simp only [lift, w297740, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (w473674 ((w439844 _ analyticAt_id).fun_sub (w884019 _ (w473674 c b))) d)
theorem v537254 : w811879 := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := v179057 D
  obtain ⟨γ, g⟩ := A.w404988 h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : w704041 D y₀ χ := fun v q => (p v q).2
  have P := A.w715738 h
  let b : w295602 n ℂ →ₗ[ℝ] w295602 m ℝ := reLm.compLeft _ ∘ₗ (w246276 ℂ α).mulVecLin.restrictScalars ℝ
  have w277002 : ∀ ξ, reLm ∘ (w246276 ℂ α *ᵥ v132881 D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.w551844]; rfl
  have k : ∀ ξ, b ξ ∈ w283160 L' (w246276 ℝ α *ᵥ y₀) → ∃ y ∈ w686899 D y₀, w246276 ℝ α *ᵥ y = w353116 L' (w246276 ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.v754893 h).surjOn ((w062206 P).1.ge ⟨_, q, rfl⟩)
  have w573381 : ∀ y ∈ w686899 D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => w846690 ((-2 : ℝ) • reLm) (w340815 (w338475 (w686899.v451400 q)) (v881710 ξ))
  have hs := fun y q ξ => sub_mem (w066881 ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (w154881 (v801397 (w573381 y q ξ)) (v881710 ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' w283160 L' (w246276 ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (w353116 L' (w246276 ℝ α *ᵥ y₀) (b ξ) - w246276 ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (w498614.linear_preimage b), ⟨by simp, by simpa using (w328778 P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, w345266 (analyticAt_const.fun_add
      (w618743 γ (((w981162 q.2).comp (w618743 b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (w328778 P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : w295602 n ℂ) = 0 from funext fun _ => map_zero _, w072619 h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (w799412 (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (w161806 (A.w648953 e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := w719490 (w338475 h) q.1
    have t := A.w744651 h a (v674970 ξ) e0 (w277002 ξ ▸ q.2) (w277002 ξ ▸ e)
    have := w074002 h (w686899.v451400 a) (v674970 ξ) e0 t (w573381 y a ξ) (hs y a ξ) (w670964 h (w686899.v451400 a) (v674970 ξ) e0 t p ((A.w265582 h a).1 χ p) (v881710 ξ) e1)
    rw [sub_add_cancel, v989340] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, w573381 y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, w780697⟩ := (w062206 P).1.le (A.v357690 h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (w246276 ℂ α *ᵥ ξ) = u := by
    have z := w916007 (D := ⟨m, L', _, P⟩) u1.1
    have i := A.w429588 (Lie.w596062 L' (w246276 ℝ α *ᵥ y₀) u)
    refine ⟨w804872 (ad D.L ℂ (m₀ D y₀)) *ᵥ w246276 ℂ β *ᵥ Lie.w596062 L' (w246276 ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, w139403 (w701744 h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.w596062 L' (w246276 ℝ α *ᵥ y₀) u)) (w497102 (D := ⟨m, L', _, P⟩) (w246276 ℝ α *ᵥ y₀) u)⟩
    · rw [w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (w340815 (w338475 h) (w340815 (w338475 h) i)) (w340815 (w338475 h) i))
    · simp only [w063846.w046811] at z
      simp only [w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.w198630, A.v104270, A.w676887, w758509, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, w823203⟩ := v999912 h (w686899.v451400 a) x0 e (A.w744651 h a x0 e (f ▸ u1) (f ▸ w780697.symm)) (v801397 c)
  have w748634 := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (w154881 (v801397 c) t1))
  obtain ⟨p0, p1, p2⟩ := v584265 x0 t1 w748634
  have w874698 := (w277002 _).symm.trans ((congrArg (fun x => reLm ∘ (w246276 ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) w874698).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, v799816 h w748634]; abel
  · simp only [w874698, w780697, g y a, lift, p1, p2, w823203, w110952 (w686899.v451400 a) c, add_sub_cancel_right]
end w175273.S
