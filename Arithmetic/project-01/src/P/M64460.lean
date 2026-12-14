module
public import P.M72827

@[expose] public section

noncomputable section

namespace w439130.w611278

open Filter Asymptotics Topology
open scoped ContDiff

variable {g : ℕ}

private def w463288 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M) : (Fin g → ℂ) → Fin g → ℂ :=
  fun z j => w304546 M τ z (I j) / w304546 M τ z b -
    w225383 M τ b (I j) z₀

private def w566731 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M) :
    ((Fin g → ℂ) → ℂ) →ₐ[ℂ] (w748910 M τ b → ℂ) where
  toFun f y := f (w463288 M τ b z₀ I y)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
  {z₀ : w748910 M τ b} {I : Fin g → w935068 g M}

private lemma w332716 (j : Fin g) (y : w748910 M τ b) :
    (w615121 M τ b z₀ I j : w748910 M τ b → ℂ) y =
      w463288 M τ b z₀ I y j :=
  rfl

private lemma w440234 : w463288 M τ b z₀ I z₀ = 0 :=
  funext fun _ => sub_self _

private lemma w955712 {T : (Fin g → ℂ) → ℂ}
    (hT : T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)) :
    w566731 M τ b z₀ I T ∈ w558961 M τ b := by
  have h : (Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)).map
      (w566731 M τ b z₀ I) ≤ w558961 M τ b := by
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (w615121 M τ b z₀ I j).2
  exact h ⟨T, hT, rfl⟩

private lemma w526354 {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin g → ℂ) ℂ) :
    (fun w : Fin g → ℂ => f fun _ => w) ∈
      Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j) := by
  classical
  have key : (fun w : Fin g → ℂ => f fun _ => w) = ∑ r : Fin n → Fin g,
      (∏ m, fun w : Fin g → ℂ => w (r m)) *
        algebraMap ℂ ((Fin g → ℂ) → ℂ) (f fun m => Pi.single (r m) 1) := by
    funext w
    have hw : (fun _ : Fin n => w) =
        fun _ => ∑ j, w j • (Pi.single j 1 : Fin g → ℂ) := by
      funext _
      ext k
      simp [Pi.single_apply]
    rw [hw, f.map_sum]
    simp only [ContinuousMultilinearMap.map_smul_univ, Finset.sum_apply, Pi.mul_apply,
      Finset.prod_apply, smul_eq_mul]
    rfl
  rw [key]
  refine Subalgebra.sum_mem _ fun r _ => Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ fun m _ => Algebra.subset_adjoin ⟨r m, rfl⟩) ?_
  exact Subalgebra.algebraMap_mem _ _

private lemma w813070 {G : (Fin g → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    ∃ T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j),
      (fun w => G w - T w) =O[𝓝 0] fun w => ‖w‖ ^ k := by
  obtain ⟨p, hp⟩ := hG
  refine ⟨fun w => p.partialSum k w, ?_, by simpa using hp.isBigO_sub_partialSum_pow k⟩
  have h : (fun w => p.partialSum k w) = ∑ i ∈ Finset.range k, fun w => p i fun _ => w := by
    funext w
    simp [FormalMultilinearSeries.partialSum, Finset.sum_apply]
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => w526354 (p i)

private lemma w202540 {k : ℕ} {Q : (Fin g → ℂ) → ℂ}
    (hQ : ∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w)
    (hO : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1)) (w : Fin g → ℂ) : Q w = 0 := by
  by_contra hw
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (continuous_id.smul continuous_const) 0 0 (by simp)
  have h1 : (fun t : ℂ => Q (t • w)) =O[𝓝 0] fun t => ‖t • w‖ ^ (k + 1) := hO.comp_tendsto ht
  have h2 : (fun t : ℂ => ‖t • w‖ ^ (k + 1)) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    IsBigO.of_bound (‖w‖ ^ (k + 1)) (Eventually.of_forall fun t => by
      simp [norm_smul, mul_pow, mul_comm])
  have h3 : (fun t : ℂ => Q w * t ^ k) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    (h1.trans h2).congr_left fun t => by rw [hQ, mul_comm]
  have h5 : (fun t : ℂ => t ^ k) =o[𝓝[≠] 0] fun t : ℂ => t ^ k :=
    (((isBigO_const_mul_left_iff hw).mp h3).trans_isLittleO
      (isLittleO_pow_pow (Nat.lt_succ_self k))).mono nhdsWithin_le_nhds
  exact isLittleO_irrefl
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0}ᶜ : Set ℂ)) =>
      pow_ne_zero k ht).frequently h5

private lemma w561795 {a : w558961 M τ b} :
    a ∈ w093732 M τ b z₀ ↔ (a : w748910 M τ b → ℂ) z₀ = 0 :=
  RingHom.mem_ker

private lemma w499437
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    {a : w748910 M τ b → ℂ} (ha : a ∈ w558961 M τ b) :
    ∃ F : (Fin g → ℂ) → ℂ, AnalyticAt ℂ F (z₀ : Fin g → ℂ) ∧ ∀ y, a y = F y := by
  change a ∈ Algebra.adjoin ℂ (Set.range (w225383 M τ b)) at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨fun z => w304546 M τ z c / w304546 M τ z b, (hθ c).div (hθ b) z₀.2,
      fun _ => rfl⟩
  | algebraMap r => exact ⟨fun _ => r, analyticAt_const, fun _ => rfl⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', w163009⟩ := hx'
    exact ⟨F + F', hF.add hF', fun y => by rw [Pi.add_apply, hxF, w163009]; rfl⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', w163009⟩ := hx'
    exact ⟨F * F', hF.mul hF', fun y => by rw [Pi.mul_apply, hxF, w163009]; rfl⟩

private lemma w547504
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    {a : w748910 M τ b → ℂ} (ha : a ∈ w558961 M τ b) :
    Tendsto a (𝓝 z₀) (𝓝 (a z₀)) := by
  obtain ⟨F, hF, haF⟩ := w499437 hθ ha
  have h : a = fun y : w748910 M τ b => F y := funext haF
  rw [h]
  exact hF.continuousAt.tendsto.comp (continuous_subtype_val.tendsto z₀)

private lemma w864338
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    {a : w558961 M τ b} (ha : (a : w748910 M τ b → ℂ) z₀ = 0) :
    (fun y : w748910 M τ b => (a : w748910 M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ := by
  obtain ⟨F, hF, haF⟩ := w499437 hθ a.2
  have h0 : F z₀ = 0 := (haF z₀).symm.trans ha
  have h := (hF.differentiableAt.hasFDerivAt.isBigO_sub).comp_tendsto
    (continuous_subtype_val.tendsto z₀)
  exact h.norm_right.congr_left fun y => by simp [haF, h0]

private lemma w505107
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : w558961 M τ b} (ha : a ∈ w093732 M τ b z₀ ^ n) :
    (fun y : w748910 M τ b => (a : w748910 M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero]
    exact (w547504 hθ a.2).isBigO_one ℝ
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun m hm p hp => ?_) (fun x x' hx hx' => ?_)
    · have h := (ih hm).mul (w864338 hθ (w561795.mp hp))
      exact h.congr (fun y => rfl) (fun y => (pow_succ _ _).symm)
    · exact (hx.add hx').congr_left fun y => rfl

private lemma w762324
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : w558961 M τ b}
    (ha : algebraMap _ (w674193 M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ n) :
    (fun y : w748910 M τ b => (a : w748910 M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff (w093732 M τ b z₀).primeCompl] at ha
  obtain ⟨⟨i, s⟩, hs⟩ := ha
  rw [← map_mul, IsLocalization.eq_iff_exists (w093732 M τ b z₀).primeCompl] at hs
  obtain ⟨t, ht⟩ := hs
  have w713276 : ∀ u : (w093732 M τ b z₀).primeCompl,
      ((u : w558961 M τ b) : w748910 M τ b → ℂ) z₀ ≠ 0 :=
    fun u h => u.2 (w561795.mpr h)
  have hw0 : (((t : w558961 M τ b) * s : w558961 M τ b) :
      w748910 M τ b → ℂ) z₀ ≠ 0 := mul_ne_zero (w713276 t) (w713276 s)
  have hw := w547504 hθ ((t : w558961 M τ b) * s).2
  have h1 := w505107 hθ n (Ideal.mul_mem_left _ (t : w558961 M τ b) i.2)
  have h2 := (hw.inv₀ hw0).isBigO_one ℝ
  refine (h1.mul h2).congr' ?_ (Eventually.of_forall fun y => mul_one _)
  filter_upwards [hw.eventually_ne hw0] with y hy
  have e := congrArg (fun x : w558961 M τ b => (x : w748910 M τ b → ℂ) y) ht
  set w589363 := ((t : w558961 M τ b) : w748910 M τ b → ℂ)
  set sf := ((s : w558961 M τ b) : w748910 M τ b → ℂ)
  set w825404 := ((i : w558961 M τ b) : w748910 M τ b → ℂ)
  change w589363 y * ((a : w748910 M τ b → ℂ) y * sf y) = w589363 y * w825404 y at e
  change w589363 y * sf y ≠ 0 at hy
  change w589363 y * w825404 y * (w589363 y * sf y)⁻¹ = _
  rw [← e, show w589363 y * ((a : w748910 M τ b → ℂ) y * sf y) =
    (a : w748910 M τ b → ℂ) y * (w589363 y * sf y) by ring, mul_inv_cancel_right₀ hy]

private lemma w834952 (x : w674193 M τ b z₀) : ∃ c : ℂ,
    x - algebraMap _ _ (algebraMap ℂ (w558961 M τ b) c) ∈
      IsLocalRing.maximalIdeal (w674193 M τ b z₀) := by
  obtain ⟨⟨r, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (w093732 M τ b z₀).primeCompl x
  set sf := ((s : w558961 M τ b) : w748910 M τ b → ℂ)
  have hs : sf z₀ ≠ 0 := fun h => s.2 (w561795.mpr h)
  refine ⟨(r : w748910 M τ b → ℂ) z₀ / sf z₀, ?_⟩
  have hu : IsUnit (algebraMap _ (w674193 M τ b z₀) (s : w558961 M τ b)) :=
    IsLocalization.map_units _ s
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, sub_mul, IsLocalization.mk'_spec, ← map_mul, ← map_sub,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (w093732 M τ b z₀),
    w561795]
  change (r : w748910 M τ b → ℂ) z₀ - (r : w748910 M τ b → ℂ) z₀ / sf z₀ * sf z₀ = 0
  rw [div_mul_cancel₀ _ hs, sub_self]

private def w732762 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M) (k : ℕ)
    (x : w674193 M τ b z₀) : Prop :=
  ∃ (a : w558961 M τ b) (Q : (Fin g → ℂ) → ℂ),
    (∀ y, (a : w748910 M τ b → ℂ) y = Q (w463288 M τ b z₀ I y)) ∧
    (∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w) ∧
    x - algebraMap _ _ a ∈ IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ (k + 1)

private lemma w915199 {k : ℕ} {x x' : w674193 M τ b z₀}
    (hx : w732762 M τ b z₀ I k x) (hx' : w732762 M τ b z₀ I k x') :
    w732762 M τ b z₀ I k (x + x') := by
  obtain ⟨a, Q, ha, hQ, hd⟩ := hx
  obtain ⟨a', Q', ha', hQ', hd'⟩ := hx'
  refine ⟨a + a', fun w => Q w + Q' w, fun y => ?_, fun t w => ?_, ?_⟩
  · change (a : w748910 M τ b → ℂ) y + (a' : w748910 M τ b → ℂ) y = _
    rw [ha, ha']
  · change Q (t • w) + Q' (t • w) = t ^ k * (Q w + Q' w)
    rw [hQ, hQ']; ring
  · rw [map_add, add_sub_add_comm]
    exact add_mem hd hd'

private lemma w070951 (hgen : w789195 M τ b z₀ I)
    (x : w674193 M τ b z₀)
    (hx : x ∈ IsLocalRing.maximalIdeal (w674193 M τ b z₀)) :
    w732762 M τ b z₀ I 1 x := by
  rw [hgen] at hx
  refine Submodule.span_induction ?_ ?_ (fun x x' _ _ hx hx' => w915199 hx hx')
    ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact ⟨w615121 M τ b z₀ I j, fun w => w j, w332716 j,
      fun t w => by simp, by simp⟩
  · exact ⟨0, 0, fun _ => rfl, fun _ _ => by simp, by simp⟩
  · intro c x hxm hx
    obtain ⟨a, Q, ha, hQ, hd⟩ := hx
    obtain ⟨l, hl⟩ := w834952 c
    have w131043 : x ∈ IsLocalRing.maximalIdeal (w674193 M τ b z₀) := by
      rw [hgen]; exact hxm
    refine ⟨algebraMap ℂ _ l * a, fun w => l * Q w, fun y => ?_, fun t w => ?_, ?_⟩
    · change l * (a : w748910 M τ b → ℂ) y = _
      rw [ha]
    · change l * Q (t • w) = t ^ 1 * (l * Q w)
      rw [hQ]; ring
    · rw [smul_eq_mul, map_mul, show c * x - algebraMap _ _ (algebraMap ℂ _ l) * algebraMap _ _ a =
        (c - algebraMap _ _ (algebraMap ℂ (w558961 M τ b) l)) * x +
          algebraMap _ _ (algebraMap ℂ (w558961 M τ b) l) * (x - algebraMap _ _ a) by ring]
      rw [pow_succ, pow_one] at hd ⊢
      exact add_mem (Ideal.mul_mem_mul hl w131043) (Ideal.mul_mem_left _ _ hd)

private lemma w315685 (hgen : w789195 M τ b z₀ I) (k : ℕ) :
    ∀ x ∈ IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ k,
      w732762 M τ b z₀ I k x := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨c, hc⟩ := w834952 x
    exact ⟨algebraMap ℂ _ c, fun _ => c, fun _ => rfl, fun t w => by simp, by simpa using hc⟩
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_)
      (fun x x' hx hx' => w915199 hx hx')
    obtain ⟨a, Q, ha, hQ, hd⟩ := ih m hm
    obtain ⟨a', Q', ha', hQ', hd'⟩ := w070951 hgen n hn
    refine ⟨a * a', fun w => Q w * Q' w, fun y => ?_, fun t w => ?_, ?_⟩
    · change (a : w748910 M τ b → ℂ) y * (a' : w748910 M τ b → ℂ) y = _
      rw [ha, ha']
    · change Q (t • w) * Q' (t • w) = t ^ (k + 1) * (Q w * Q' w)
      rw [hQ, hQ']; ring
    · have hA : algebraMap _ (w674193 M τ b z₀) a ∈
          IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ k := by
        have h := Ideal.sub_mem _ hm (Ideal.pow_le_pow_right (Nat.le_succ k) hd)
        simpa using h
      rw [map_mul, show m * n - algebraMap _ _ a * algebraMap _ _ a' =
        (m - algebraMap _ _ a) * n + algebraMap _ _ a * (n - algebraMap _ _ a') by ring]
      refine add_mem ?_ ?_
      · rw [pow_succ _ (k + 1)]
        exact Ideal.mul_mem_mul hd hn
      · rw [show k + 1 + 1 = k + (1 + 1) by ring, pow_add]
        exact Ideal.mul_mem_mul hA hd'

private lemma w510134 {D : Set (Fin g → ℂ)} {x : D} (hD : D ∈ 𝓝 (x : Fin g → ℂ))
    {f : (Fin g → ℂ) → ℂ} {h : (Fin g → ℂ) → ℝ} :
    (fun y : D => f y) =O[𝓝 x] (fun y : D => h y) ↔ f =O[𝓝 (x : Fin g → ℂ)] h := by
  rw [← nhdsWithin_eq_nhds.mpr hD, ← map_nhds_subtype_val, isBigO_map]
  rfl

private lemma w411153
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ)) :
    AnalyticAt ℂ (w463288 M τ b z₀ I) (z₀ : Fin g → ℂ) :=
  AnalyticAt.pi fun j => ((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const

private lemma w103127
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    (w513829 : w856286 M τ b I z₀ ≠ 0) :
    ∃ ψ : (Fin g → ℂ) → Fin g → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = z₀ ∧
      (∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (w463288 M τ b z₀ I z) = z) ∧
      ∀ᶠ w in 𝓝 0, w463288 M τ b z₀ I (ψ w) = w := by
  have hΦ := w411153 hθ (I := I)
  have w120671 : w463288 M τ b z₀ I z₀ = 0 := w440234
  have hcomp : ∀ j, DifferentiableAt ℂ (fun z => w304546 M τ z (I j) /
      w304546 M τ z b - w225383 M τ b (I j) z₀) (z₀ : Fin g → ℂ) :=
    fun j => (((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const).differentiableAt
  have hL : ∀ v j, fderiv ℂ (w463288 M τ b z₀ I) z₀ v j =
      fderiv ℂ (fun w => w304546 M τ w (I j) / w304546 M τ w b) z₀ v := by
    intro v j
    change fderiv ℂ (fun z j => w304546 M τ z (I j) / w304546 M τ z b -
      w225383 M τ b (I j) z₀) z₀ v j = _
    rw [fderiv_pi (φ := fun j z => w304546 M τ z (I j) / w304546 M τ z b -
      w225383 M τ b (I j) z₀) hcomp]
    simp [fderiv_sub_const]
  have w557112 : LinearMap.det (fderiv ℂ (w463288 M τ b z₀ I) z₀ :
      (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix']
    unfold w856286 at w513829
    convert w513829 using 2
    ext j k
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply, ContinuousLinearMap.coe_coe, hL]
  let e := ((fderiv ℂ (w463288 M τ b z₀ I) z₀ :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ).equivOfDetNeZero w557112).toContinuousLinearEquiv
  have he : (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) = fderiv ℂ (w463288 M τ b z₀ I) z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf' : HasFDerivAt (w463288 M τ b z₀ I) (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) z₀ := by
    rw [he]; exact hΦ.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω (w463288 M τ b z₀ I) z₀ := hΦ.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hf' hn
  have han := (hc.to_localInverse hf' hn).analyticAt
  have hinv := hs.localInverse_apply_image
  have hright := hs.eventually_right_inverse
  rw [w120671] at han hinv hright
  exact ⟨hc.localInverse hf' hn, han, hinv, hs.eventually_left_inverse, hright⟩

private lemma w122167
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    (hgen : w789195 M τ b z₀ I) {ψ : (Fin g → ℂ) → Fin g → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (w774950 : ψ 0 = z₀)
    (hright : ∀ᶠ w in 𝓝 0, w463288 M τ b z₀ I (ψ w) = w) (k : ℕ)
    (a : w558961 M τ b)
    (ha : (fun z : w748910 M τ b => (a : w748910 M τ b → ℂ) z) =O[𝓝 z₀]
      fun z : w748910 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) :
    algebraMap (w558961 M τ b) (w674193 M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ k := by
  have hD : w748910 M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have w005699 : (fun w => ψ w - z₀) =O[𝓝 0] fun w => w := by
    simpa [w774950] using hψ.differentiableAt.hasFDerivAt.isBigO_sub
  have w032352 : Tendsto ψ (𝓝 0) (𝓝 (z₀ : Fin g → ℂ)) := by
    simpa [w774950] using hψ.continuousAt.tendsto
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hk : (fun y : w748910 M τ b => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1)) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ k := by
      have h1 : (fun y : w748910 M τ b => ‖(y : Fin g → ℂ) - z₀‖) =O[𝓝 z₀]
          fun _ => (1 : ℝ) :=
        (((continuous_subtype_val.sub continuous_const).norm).tendsto z₀).isBigO_one ℝ
      simpa [pow_succ] using (isBigO_refl (fun y : w748910 M τ b =>
        ‖(y : Fin g → ℂ) - z₀‖ ^ k) _).mul h1
    obtain ⟨c, Q, hc, hQ, hd⟩ := w315685 hgen k _ (ih a (ha.trans hk))
    rw [← map_sub] at hd
    have h1 := w762324 hθ (k + 1) hd
    have h2 : (fun y : w748910 M τ b => (c : w748910 M τ b → ℂ) y) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1) :=
      (ha.sub h1).congr_left fun y => by
        change (a : w748910 M τ b → ℂ) y - ((a : w748910 M τ b → ℂ) y -
          (c : w748910 M τ b → ℂ) y) = _
        ring
    have h3 : (fun z => Q (w463288 M τ b z₀ I z)) =O[𝓝 (z₀ : Fin g → ℂ)]
        fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ (k + 1) := by
      rw [← w510134 hD]
      exact h2.congr_left fun y => hc y
    have h4 : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) := by
      have h5 := h3.comp_tendsto w032352
      have w911673 : (fun w => ‖ψ w - z₀‖ ^ (k + 1)) =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) :=
        w005699.norm_norm.pow (k + 1)
      exact (h5.trans w911673).congr' (hright.mono fun w hw => by
        change Q (w463288 M τ b z₀ I (ψ w)) = Q w
        rw [hw]) EventuallyEq.rfl
    have hc0 : c = 0 := Subtype.ext (funext fun y => by
      rw [hc y, w202540 hQ h4]; rfl)
    simpa [hc0] using hd

private lemma w969240
    (hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ))
    {ψ : (Fin g → ℂ) → Fin g → ℂ} (hψ : AnalyticAt ℂ ψ 0) (w774950 : ψ 0 = z₀)
    (hleft : ∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (w463288 M τ b z₀ I z) = z)
    (H : (Fin g → ℂ) → ℂ) (hH : AnalyticAt ℂ H z₀) (k : ℕ) :
    ∃ a : w558961 M τ b,
      (fun z : w748910 M τ b => H z - (a : w748910 M τ b → ℂ) z) =O[𝓝 z₀]
        fun z : w748910 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k := by
  have hD : w748910 M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have hΦ := w411153 hθ (I := I)
  have w120671 : w463288 M τ b z₀ I z₀ = 0 := w440234
  have w002268 : (fun z => w463288 M τ b z₀ I z) =O[𝓝 (z₀ : Fin g → ℂ)] fun z => z - z₀ := by
    simpa [w120671] using hΦ.differentiableAt.hasFDerivAt.isBigO_sub
  have w765527 : Tendsto (w463288 M τ b z₀ I) (𝓝 (z₀ : Fin g → ℂ)) (𝓝 0) := by
    simpa [w120671] using hΦ.continuousAt.tendsto
  have hG : AnalyticAt ℂ (H ∘ ψ) 0 := by
    refine AnalyticAt.comp ?_ hψ
    rw [w774950]; exact hH
  obtain ⟨T, hT, w382930⟩ := w813070 hG k
  refine ⟨⟨w566731 M τ b z₀ I T, w955712 hT⟩, ?_⟩
  change (fun y : w748910 M τ b =>
      (fun z => H z - T (w463288 M τ b z₀ I z)) (y : Fin g → ℂ)) =O[𝓝 z₀]
    fun y : w748910 M τ b =>
      (fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k) (y : Fin g → ℂ)
  refine (w510134 hD (f := fun z => H z - T (w463288 M τ b z₀ I z))
    (h := fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k)).mpr ?_
  have h1 := w382930.comp_tendsto w765527
  have h2 : (fun z => ‖w463288 M τ b z₀ I z‖ ^ k) =O[𝓝 (z₀ : Fin g → ℂ)]
      fun z => ‖z - z₀‖ ^ k := w002268.norm_norm.pow k
  refine (h1.trans h2).congr' (hleft.mono fun z hz => ?_) EventuallyEq.rfl
  change H (ψ (w463288 M τ b z₀ I z)) - T (w463288 M τ b z₀ I z) = _
  rw [hz]

theorem w994466 : w343945 := by
  intro hT g M τ hτ b z₀ I w513829 hgen
  have hθ : ∀ c, AnalyticAt ℂ (fun z => w304546 M τ z c) (z₀ : Fin g → ℂ) :=
    fun c => hT g M τ hτ c z₀ (Set.mem_univ _)
  obtain ⟨ψ, hψ, w774950, hleft, hright⟩ := w103127 hθ w513829
  exact ⟨fun k a ha => w122167 hθ hgen hψ w774950 hright k a ha,
    fun H hH k => w969240 hθ hψ w774950 hleft H hH k⟩

end w439130.w611278
