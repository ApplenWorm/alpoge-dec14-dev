module

public import P.M06631

public import P.M82173

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w714229

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem w766684 : w485894 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem w244970 {γ : ℝ → NNReal} (c : NNReal) (hγ : w485894 p γ) :
    w485894 p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem w286979 {γ γ' : ℝ → NNReal} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    w485894 p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem w100924 (t : OnePoint (ZMod p)) : v427928 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem w888454 (s : OnePoint (ZMod p)) : w924615 s ≠ 0 := by
  simpa using (w985597 (w100924 s).symm).ne_zero 0

private theorem w411955 (B : w052702 p M) {γ γ' : ℝ → NNReal} (hγ : w485894 p γ)
    (hγ' : w485894 p γ') (t : OnePoint (ZMod p)) :
    v957874 B (γ + γ') t = w357961.w903466.box (v957874 B γ t) (v957874 B γ' t) :=
  w052702.w793539 B hγ hγ' (w888454 t)

private theorem w336226 (B : w052702 p M) {γ : ℝ → NNReal} (hγ : w485894 p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : v957874 B (c • γ) t = c • v957874 B γ t :=
  w052702.w306921 B hγ c (w888454 t)

private theorem w631275 (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (v812354 p N z s) (v812354 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := w228926 p (Finset.map (v343061 p) N) (fun v => z (Function.invFun (v343061 p) v))
    (fun v => z' (Function.invFun (v343061 p) v)) (v343061 p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (v343061 p).injective _] at h
  exact h

private theorem w302915 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : w357961.w560912.w880964 n n')
    (hz : ∀ v ∈ N, w357961.w903466.w478944 n n' (z v)) : w357961.w903466.w478944 n n' (v812354 p N z s) := by
  refine (hn.w083920).mp (w275538 p _ _ _ hn fun v w573381 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp w573381
  rw [Function.leftInverse_invFun (v343061 p).injective u]
  exact (hn.w083920).mpr (hz u hu)

private theorem w282361 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : w357961.w560912.w880964 n n')
    (hz : ∀ v ∈ N, w357961.w903466.w478944 n n' (z v)) (c : NNReal) :
    v812354 p N (fun v => w357961.w903466.box (z v) (c • n)) s =
      w357961.w903466.box (v812354 p N z s) (((N.card : NNReal) * c) • n) := by
  have h := w406516 p (Finset.map (v343061 p) N) (fun v => z (Function.invFun (v343061 p) v))
    (v343061 p s) hn (fun v w573381 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp w573381
      rw [Function.leftInverse_invFun (v343061 p).injective u]
      exact (hn.w083920).mpr (hz u hu)) (fun _ => c)
  simpa [v812354, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem w507107 {B : w052702 p M} {γ : ℝ → NNReal}
    (hγ : w485894 p γ) {y : M.F} (hy : w714229.v010796 B γ y) :
    w105516 (fun v => w714229.w803705 B γ (Function.invFun (v343061 p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (v343061 (K := w702044 p) p) (v343061 p u) = u :=
    Function.leftInverse_invFun (v343061 p).injective
  have h0 : Function.invFun (v343061 (K := w702044 p) p) ((0 : w702044 p) : OnePoint (w702044 p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (w702044 p))).symm
  have h1 : Function.invFun (v343061 (K := w702044 p) p) ((1 : w702044 p) : OnePoint (w702044 p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (v343061 (K := w702044 p) p) (OnePoint.infty : OnePoint (w702044 p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact v010796.w781298 hγ hy w254759
  · exact v010796.w781298 hγ hy (OnePoint.coe_ne_infty _)
  · exact v010796.w781298 hγ hy (OnePoint.coe_ne_infty _)

private theorem w478907 {B : w052702 p M} {γ : ℝ → NNReal} (hγ : w485894 p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, w714229.v010796 B γ (y v))
    (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => w357961.w903466.box (ω • w714229.v957874 B γ v) (y v)) s =
      w357961.w903466.box
        (w357961.w903466.box ((((N.card : NNReal) * ω - w964486 N ω) / 2) • w714229.V B γ)
          (w964486 N ω • w714229.v957874 B γ (v054334 N ω s)))
        (v812354 p N y s) := by
  have w698479 : w357961.w560912.w880964 (w714229.V B γ) (w714229.V' B γ) :=
    w816516 B hγ
  have w068746 : ∀ v, w357961.w903466.w478944 (w714229.V B γ) (w714229.V' B γ)
      (w714229.w803705 B γ v) := fun v => (w770024 B hγ hγ v).1
  have w484628 : ∀ v ∈ N, w357961.w903466.w478944 (w714229.V B γ) (w714229.V' B γ) (y v) :=
    fun v w573381 => v010796.w770024 hγ (hy v w573381)
  have w745081 : ∀ (c : NNReal) v, c • w714229.v957874 B γ v =
      w357961.w903466.box (c • w714229.w803705 B γ v) ((c * (1 / 2)) • w714229.V B γ) := by
    intro c v
    rw [← (w354287 B hγ v).1, w357961.w903466.w658576, smul_smul]
  have hz : ∀ v ∈ N, w357961.w903466.w478944 (w714229.V B γ) (w714229.V' B γ)
      (w357961.w903466.box (ω • w714229.w803705 B γ v) (y v)) :=
    fun v w573381 => w357961.w903466.w478944.box w698479 ((w068746 v).smul ω) (w484628 v w573381)
  have w833458 : ∀ v ∈ N, w357961.w903466.box (ω • w714229.v957874 B γ v) (y v) =
      w357961.w903466.box (w357961.w903466.box (ω • w714229.w803705 B γ v) (y v))
        ((ω * (1 / 2)) • w714229.V B γ) := fun v w573381 => by
    rw [w745081]
    exact w064070 w698479 ((w068746 v).smul ω) (w484628 v w573381) _
  rw [w996528 N s w833458, w282361 N s w698479 hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (v343061 (K := w702044 p) p) (v343061 p u) = u :=
    Function.leftInverse_invFun (v343061 p).injective
  have w631905 := w332306 p (w136977 B)
    (w906104 hγ hI) N
    (fun v => y (Function.invFun (v343061 p) v))
    (fun v w573381 => by simpa only [hinv] using w507107 hγ (hy v w573381))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at w631905
  change v812354 p N (fun v => w357961.w903466.box (ω • w714229.w803705 B γ v) (y v)) s =
    w357961.w903466.box (w964486 N ω • w714229.w803705 B γ (v054334 N ω s)) (v812354 p N y s) at w631905
  have hA := (w068746 (v054334 N ω s)).smul (w964486 N ω)
  have hY := w302915 N s w698479 w484628
  rw [w631905, w745081, w357961.w903466.w661912 (_ • w714229.V B γ),
    (w357961.w903466.w478944.w920465 w698479 hA _ _).1,
    ← w064070 w698479 hA hY]
  have hle : w964486 N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using w442408 N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem w912828 (B : w052702 p M) : w714229.V B 0 = 0 := by
  have h := w849428 B (w766684 (p := p)) 0
  rwa [zero_smul, w357961.w903466.v720974] at h

private theorem w896564 (B : w052702 p M) {γ : ℝ → NNReal} (hγ : w485894 p γ)
    (v : OnePoint (ZMod p)) :
    w714229.v957874 B γ v ∈ w357961.w903466.w615998 (w387106 B fun _ => v) := by
  classical
  have w604799 : w077896 (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨w766684, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, w766684]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := w077896.v509008 B w604799
  rw [w077896.w950804 B w604799 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [w912828, w357961.w903466.w305512] using h

private theorem w684114 {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    w485894 q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def w388668 (B : w052702 p M) (g : w921064 p) : w052702 p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    w553964 := fun ι _ S => (B.w553964 ι _).trans (B.a.w553964 g ι S) }

private theorem w528811 (B : w052702 p M) (g : w921064 p) (γ : ℝ → NNReal) {d : v954643 p} (hd : d ≠ 0) :
    (w388668 B g).F γ d = B.F γ ((g : v954643 p ≃ₗ[ZMod p] v954643 p) d) := by
  unfold w052702.F
  split_ifs with h
  · exact congrArg (w357961.w322504.w842033 B.φ (B.w553964 Unit)) ((B.B.w740982 ⟨γ, h⟩).w062493 g d hd)
  · rfl

private theorem w715874 (B : w052702 p M) (g : w921064 p) (γ : ℝ → NNReal) {φ : w042895 p}
    (hφ : w736061 p φ) :
    (w388668 B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : v954643 p ≃ₗ[ZMod p] v954643 p).symm : v954643 p →ₗ[ZMod p] v954643 p)) := by
  unfold w052702.H
  split_ifs with h
  · exact congrArg (w357961.w322504.w842033 B.φ (B.w553964 Unit)) ((B.B.w740982 ⟨γ, h⟩).w985462 g φ hφ)
  · rfl

private theorem w039342 (g : w921064 p) {φ : w042895 p} (hφ : w736061 p φ) :
    w736061 p (φ ∘ₗ ((g : v954643 p ≃ₗ[ZMod p] v954643 p).symm : v954643 p →ₗ[ZMod p] v954643 p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : v954643 p ≃ₗ[ZMod p] v954643 p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : v954643 p ≃ₗ[ZMod p] v954643 p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem w909590 (v : v954643 p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem w845680 (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def v073843 (ψ : w042895 p) (w : v954643 p) (hw : ψ w = 0) : v954643 p ≃ₗ[ZMod p] v954643 p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def w013998 (ψ : w042895 p) (w : v954643 p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : w921064 p :=
  ⟨v073843 ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem w828192 {ψ : w042895 p} {w : v954643 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : v954643 p) : (w013998 ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem w251460 {ψ : w042895 p} {w : v954643 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : w246182 (w013998 ψ w hw hψ) (w864331 p m) = w864331 p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem w752503 (i : ℕ) {d : v954643 p} {φ : w042895 p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : w921064 p, g.1 (e p i) = d ∧ w246182 g (w864331 p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, w246182 g (w864331 p m) = w864331 p m := by
  obtain ⟨k, hik, hdk, w157691⟩ :=
    ((eventually_gt_atTop i).and ((w909590 d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : w864331 p i (e p k) = 0 := by simp [w049190, hik']
  have w877556 : ∀ᶠ n in atTop, w864331 p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [w049190, hn.ne]
  let t₁ := w013998 (w864331 p i) (e p k) h1 w877556
  let ψ : w042895 p := φ + (1 - φ (e p i)) • w864331 p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, w157691, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, w845680, hik', ↓reduceIte]
    ring
  have w518147 : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn w999132
    simp [hψ, hn, w845680, w999132.ne']
  let t₂ := w013998 ψ (d - (e p i + e p k)) h2 w518147
  have w424197 : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk w591876
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [w828192, w828192]
    simp [w049190, Ne.symm hji, hψ, w591876, w845680, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : w864331 p i (e p i) = 1 := by simp [w049190]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, w157691, Finsupp.coe_add, Pi.add_apply, w845680, hik', ↓reduceIte]
      ring
    rw [w828192, w828192, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : w042895 p := w864331 p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change w864331 p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [w049190]
  have w612740 : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn w999132
    change w864331 p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [w424197 n (hik.trans w999132).ne' w999132.ne' hn, hn]
    simp [w049190, (hik.trans w999132).ne]
  let t₃ := w013998 χ (e p i) h3 w612740
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk w591876
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change w864331 p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [w424197 j hji hjk w591876, w591876]
      simp [w049190, Ne.symm hji]
    rw [w828192, this, zero_smul, add_zero, w424197 j hji hjk w591876]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [w828192, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change w864331 p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, w828192, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change w864331 p i w = φ ((t₂ * t₁).1 w) + (w864331 p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj w591876
    exact hfix j hj.ne (hj.trans hik).ne w591876
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm w815056
    exact hfix m (hik.trans w815056).ne' w815056.ne' hm
  · filter_upwards [w909590 d, eventually_gt_atTop k] with m hdm w815056
    have hmi : i ≠ m := (hik.trans w815056).ne
    change w246182 t₂ (w246182 t₁ (w246182 t₃ (w864331 p m))) = w864331 p m
    rw [w251460 _ _ (by simp [w845680, hmi]), w251460 _ _ (by simp [w845680, w815056.ne]),
      w251460 _ _ (by simp [hdm, w845680, hmi, w815056.ne])]

private theorem w896249 {d d' : v954643 p} (w745081 : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : w921064 p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at w745081
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have w579870 : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (w745081 1 0 (by simp [w579870])).1
  have hφ : ((d l)⁻¹ • w864331 p l) d = 1 := inv_mul_cancel₀ hl
  have w772505 : ∀ᶠ n in atTop, ((d l)⁻¹ • w864331 p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [w049190, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := w752503 0 w772505 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have w713276 : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (w745081 (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (Finsupp.ext fun l => by simpa using h l)
  have w341381 : l' ≠ 0 := by
    rintro rfl
    simp [w845680] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • w864331 p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have w367533 : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • w864331 p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [w049190, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := w752503 1 w367533 hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [w049190, w341381])
  have ht : w864331 p 1 (u 0 • e p 0) = 0 := by simp [w049190]
  have w151793 : ∀ᶠ n in atTop, w864331 p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [w049190, hn.ne]
  refine ⟨g₂ * h * w013998 (w864331 p 1) (u 0 • e p 0) ht w151793, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + w864331 p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [w049190, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + w864331 p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : w864331 p 1 (e p 1) = 1 := by simp [w049190]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def w344779 (γ : ℝ → ℝ≥0) : M.F := field B (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ

def v680926 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := v054334 N (γ μ / μ.toNNReal) s

theorem w773889 (hγ : w485894 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    w077896 (v680926 N s γ') (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ := by
  refine ⟨w492607.w477045 (w225868 N) hγ,
    fun t => w492607.w477045 (w247593 N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := w247180 N s t hμ
  simp only [v680926]
  rw [← h μ h0]
  exact ht

theorem w117456 (hγ : w485894 p γ) : w077896 (v680926 N s γ) (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ := by
  exact w773889 N s hγ fun _ _ => rfl

theorem w156030 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    w077896 (v680926 N s (γ + γ')) (hom (v929462 N) γ) (fun t => hom (w938749 N s t) γ) ∧
      w077896 (v680926 N s (γ + γ')) (hom (v929462 N) γ') fun t => hom (w938749 N s t) γ' := by
  refine ⟨w773889 N s hγ fun μ hμ => ?_, w773889 N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem w436866 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    w344779 B N s (γ + γ') = w344779 B N s γ ⊞₂ w344779 B N s γ' := by
  obtain ⟨h1, h2⟩ := w156030 N s hγ hγ' h0
  rw [w344779, w344779, w344779, ← w077896.w861004 B h1 h2,
    w492607.w787299 (w225868 N) h0]
  congr 1
  funext t
  exact w492607.w787299
    (w247593 N s t) h0

theorem w762913 {I : Set ℝ} (hγ : w485894 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    w344779 B N s (ω • γ) = v929462 N ω • V B γ ⊞₂ w964486 N ω • v957874 B γ (v054334 N ω s) := by
  have w604799 := w773889 N s (w244970 ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact w174010 f hf ω I
  have w328243 : ∀ t, hom (w938749 N s t) (ω • γ) = w938749 N s t ω • γ := fun t =>
    hhom _ (w247593 N s t).zero
  rw [w344779, w077896.w950804 B w604799 (s := v054334 N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (w225868 N).zero, w328243,
      w849428 B hγ, w336226 B hγ]
    simp [w938749]
  · rw [w328243]
    simp [w938749, Ne.symm hu]

private theorem w908020 (B : w052702 p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    w344779 B N s 0 = 0 := by
  have h := w762913 B N s w766684 (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (w225868 N).zero,
    w497277 N, w357961.w903466.v720974, w357961.w903466.v720974,
    w357961.w903466.w360789] at h
  exact h

theorem w620530 (hγ : w485894 p γ) (hγ' : w485894 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (w344779 B N s γ) (w344779 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, w492607 (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := w492607.w974248 (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact w077896.w088170 B (w773889 N s hγ fun _ _ => rfl)
    (w773889 N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (w225868 N))
    fun t => key _ (w247593 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.w543273 (y v))

def v175688 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  v812354 p N (fun v => v957874 B γ v ⊞₂ y v) s = w344779 B N s γ ⊞₂ v812354 p N y s

theorem w114042 : v175688 B N s y 0 := by
  have hl : ∀ v, B.F 0 (w924615 v) = 0 := fun v =>
    w505569 B w766684 (w888454 v) fun _ _ => rfl
  simp only [v175688, w714229.v957874, hl, w357961.w903466.w305512, w908020]

include hy

theorem v175688.w312124 {I : Set ℝ} (hγ : w485894 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : w485894 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : v175688 B N s y γ') : v175688 B N s y (ω • γ + γ') := by
  have w841152 := w244970 ω hγ
  have w918091 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have w833458 : ∀ v ∈ N, w357961.w903466.box (w714229.v957874 B (ω • γ + γ') v) (y v) =
      w357961.w903466.box (ω • w714229.v957874 B γ v)
        (w357961.w903466.box (w714229.v957874 B γ' v) (y v)) := fun v w573381 => by
    rw [w411955 B w841152 hγ' v, ← w336226 B hγ ω v]
    exact w357961.w903466.w615998.v084743 (w896564 B w841152 v)
      (w357961.w903466.w615998.w403448 (w896564 B hγ' v))
      (w868300 (hy v w573381) _)
  have hpos : ∀ v ∈ N, v010796 B γ (w357961.w903466.box (w714229.v957874 B γ' v) (y v)) := fun v w573381 =>
    v010796.box (w437200 hγ' hγ h0 v)
      (w535379 hγ (hy v w573381))
  have hX : w357961.w903466.box ((((N.card : NNReal) * ω - w964486 N ω) / 2) • V B γ)
      (w964486 N ω • w714229.v957874 B γ (v054334 N ω s)) = w344779 B N s (ω • γ) :=
    (w762913 B N s hγ hI ω).symm
  have hY : v812354 p N (fun v => w357961.w903466.box (w714229.v957874 B γ' v) (y v)) s =
      w357961.w903466.box (w344779 B N s γ') (v812354 p N y s) := h
  obtain ⟨h1, h2⟩ := w156030 N s w841152 hγ' w918091
  unfold v175688
  rw [w996528 N s w833458, w478907 hγ hI ω N hpos s, hX,
    hY, w436866 B N s w841152 hγ' w918091]
  exact (w357961.w903466.w615998.v084743 (w077896.v509008 B h1)
    (w357961.w903466.w615998.w403448 (w077896.v509008 B h2))
    (w868300
      ((w052702.w338977 B).fib N y s hy) _)).symm

theorem w207826 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    w485894 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      v175688 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨w766684, w114042 B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := w684114 (q := p) hκ n
    refine ⟨w286979 (w244970 _ hb) ih.1,
      v175688.w312124 B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem w715958 (hγ : w485894 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have w472162 : (0 : ℝ) < δ := hδ
  have w021016 : 0 < (δ : ℝ) * μ := mul_pos w472162 hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) w021016.le
  have w097362 : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have w819175 : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ w021016 w472162]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right w097362 w472162.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right w472162.le hμ.1) w819175
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ w021016] at h1
    rw [div_lt_iff₀ w021016] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem v428142 (hγ : w485894 p γ) : v175688 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with w423438
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (v812354 p N (fun v => w357961.w903466.box (w714229.v957874 B γ v) (y v)) s)
        (w357961.w903466.box (w344779 B N s γ) (v812354 p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := w715958 hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with w254170
    have w585416 : w485894 p γ' ∧ v175688 B N s y γ' :=
      w207826 B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := w585416
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [w254170, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (v812354 p N (fun v => w357961.w903466.box (w714229.v957874 B γ v) (y v)) s)
        (v812354 p N (fun v => w357961.w903466.box (w714229.v957874 B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (w631275 N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (w357961.w903466.box (w714229.v957874 B γ v) (y v))
            (w357961.w903466.box (w714229.v957874 B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (w357961.w903466.w933315 _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact w153329 B hγ hγ' (w888454 v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have w307251 : dist (w357961.w903466.box (w344779 B N s γ') (v812354 p N y s))
        (w357961.w903466.box (w344779 B N s γ) (v812354 p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (w357961.w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact w620530 B N s hγ hγ' hε hd
    have hf'' : v812354 p N (fun v => w357961.w903466.box (w714229.v957874 B γ' v) (y v)) s =
        w357961.w903466.box (w344779 B N s γ') (v812354 p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (w357961.w903466.box (w344779 B N s γ') (v812354 p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) w307251
      _ = δ * K := by rw [w423438]; ring
  unfold v175688
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem w704595 (hγ : w485894 p γ) : v812354 p N (v957874 B γ) s = w344779 B N s γ := by
  have h := v428142 B N s (y := fun _ => 0)
    (fun _ _ => (w052702.w338977 B).cone.zero) hγ
  have h0 : v812354 p N (fun _ => (0 : M.F)) s = 0 := w686456 p _ _
  unfold v175688 at h
  simpa only [w357961.w903466.w360789, h0] using h

omit hy in
theorem w126647 {d d' : v954643 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : w052702 p M, B'.m = B.m ∧
    (∀ y, B.w543273 y → B'.w543273 y) ∧ ∀ γ, w485894 p γ → ∀ v, B.F γ (w990774 p d d' v) = v957874 B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := w896249 hd
  refine ⟨w388668 B g, rfl, fun y hy d₁ φ hφ w366310 => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => w366310 (by rw [h, map_zero])
    rw [w528811 B g 1 hd₁, w715874 B g 1 hφ]
    exact hy _ _ (w039342 g hφ) (by simpa using w366310)
  · change B.F γ (w990774 p d d' v) = (w388668 B g).F γ (w924615 v)
    rw [w528811 B g γ (w888454 v)]
    congr 1
    rcases v with _ | t
    · simp [w924615, w990774, hg1]
    · simp [w924615, w990774, hg0, hg1]

end w357961.w080701.w714229
