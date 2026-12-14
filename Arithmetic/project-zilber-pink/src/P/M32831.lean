import P.M72185
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w977769 (w066881 : w867821) (b : w772616 g r ℚ) (s : w599178 r ℚ) : (v453658 1 b s)⁻¹ = v453658 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((w066881 g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    w968964, map_neg, w419177, neg_zero, smul_zero, add_zero]
  exact ((w066881 g r).1 ℚ).2.1)
theorem w688473 (w066881 : w867821) (b : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm) :
    v453658 1 b s * v599993 g r * (v453658 1 b s)⁻¹ = v602622 1 0 b ((2 : ℚ) • s) := by
  rw [v599993, w186896 w066881 (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, w580215, mul_one]
theorem w902978 (w079641 : v972529) (m1 : w819929) (w894543 : w907858) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (b : w772616 g r ℚ) {s : w599178 r ℚ}
    (hs : s.IsSymm) : v918804 (w913766 (v453658 1 b s) T) = v918804 T ∧ w340883 (w913766 (v453658 1 b s) T) = w340883 T + w343542 b ∧
      w833695 (w913766 (v453658 1 b s) T) = w833695 T + v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T)) := by
  obtain ⟨a1, a2, -⟩ := (w894543 g r).1 T hT
  have a3 := ((w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) (w833695 T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show v749107 _ _ _ = T from a1, ((w079641 g).2.2.1 _).1, show toR (1 : v460876 g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have w560602 := ((w894543 g r).2.1 (v918804 T) hT.2 (w340883 T + w343542 b) _ (a2.add (((hs.map Rat.cast).add ((w573579 (w343542 b) (w340883 T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨w560602.1, w560602.2.1, w560602.2.2.1⟩
theorem w261821 (w066881 : w867821) (w399601 : w573018) {𝔨 𝔩 : Lie (g + r)} {b : w772616 g r ℚ} {s : w599178 r ℚ} (hs : s.IsSymm)
    (c : w773707 (v453658 1 b s) 𝔨 𝔩) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    (w496948 𝔩 T → w496948 𝔨 (w913766 (v453658 1 (-b) (-s)) T)) ∧ (w668408 𝔩 T → w668408 𝔨 (w913766 (v453658 1 (-b) (-s)) T)) :=
  have h := ((w399601 g r _ (w679962 w066881 (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (w977769 w066881 b s ▸ w066414 (w315547 (w679962 w066881 (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem w263300 (w066881 : w867821) {γ : w467740 (g + r)} (h : w419489 γ) : ∃ (γ₀ : w467740 g) (b : w772616 g r ℚ) (s : w599178 r ℚ),
    v886128 γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ v886128 γ.1 = v453658 (v886128 γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (w066881 g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((w066881 g r).1 ℚ).1 _).1 h1
  obtain rfl : v886128 γ₀.1 = γ' := by
    rw [← (((w066881 g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem w822425 (x y : w772616 g r ℤ) : w308319 ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = w601501 (w973183 ℚ x) (w973183 ℚ y) := by
  rw [map_sub, w601501, ← w794504 ℚ]
  exact congrArg₂ _ ((w336280 ℚ _ _).trans (congrArg (· * _) (w336280 ℚ _ _)))
    ((w336280 ℚ _ _).trans (congrArg (· * _) (w336280 ℚ _ _)))
theorem w767446 {x y : w772616 g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |w601501 x y i j| ≤ 2 * (Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (X * Y))) := by
  have w513829 : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← w794504 ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast w713230 i j
  exact (abs_sub _ _).trans ((add_le_add (w928770 (w928770 (A := yᵀ) (fun i j => h' j i) w513829) h i j)
    (w928770 (w928770 (A := xᵀ) (fun i j => h j i) w513829) h' i j)).trans_eq (by ring))

theorem first (m1 : w819929) (w066881 : w867821) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : w467740 (g + r)) N, w419489 γ → w773707 (v886128 γ.1) 𝔥 𝔪 → w591806 𝔪.toSubmodule N → w668408 𝔥 T →
      ∃ (z : ℤ) (v : w772616 g r ℤ) (S : w599178 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ v602622 (z : ℚ) 0 (w973183 ℚ v) (w973183 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := w469817 (w043171 (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (w947696 (w613553 (g + r) × w613553 (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ w391106 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(w108492 _ 0 _ 0 (w973183 ℚ 0) 0 (w973183 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (w308319 ℚ).map_zero, (w308319 ℚ).map_zero⟩, w315849 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := w263300 w066881 hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := w605206 g r T hA.1
  have w087246 := w679962 w066881 (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := w922011 (w315547 w087246) 𝔥
  obtain ⟨v, S, h3, -⟩ := v037707 m1 w066881 (one_mem _) v₀ h1 hA.2.1 c1 (((w743280 g r).2.2 _ ((w258653 g r T hA.1).2.2.2 _ w087246).1).2.1 𝔨
    ((((w399601 g r _ w087246).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, w391106, e, w186896 w066881 h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (w540013 hm)) (entryLinearMap ℚ ℚ (w694113 g r (.inr (.inr ⟨0, hr⟩))) (w694113 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v, S, w747348, w583709, -⟩ := v037707 m1 w066881 h0 b hs hA.2.1 (e ▸ w391106) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at w747348 w583709
      rw [← e, e1, w973586, v886128, v886128, ← w336280, ← w336280] at w583709
      have t1 := (w051862 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, w835325 ℤ (γ⁻¹.1 * B * γ.1), w785456 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (w866828 t 0 v S).symm.trans (congrArg (w835325 ℚ) w583709), (w397738 t 0 v S).symm.trans (congrArg (w785456 ℚ) w583709)] at w747348
      exact w747348) _ ⟨h3, (w778801 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((w051862 _ _ _ _ _).symm.trans h4)

theorem w062216 {𝔩 : Lie (g + r)} {N : ℕ} (w079641 : v972529) (h : w117227 𝔩 N) :
    ∃ γ 𝔪, w419489 γ ∧ w773707 (v886128 γ.1) 𝔩 𝔪 ∧ w591806 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((w079641 _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := w922011 hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← w938256 hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (w659328 (v886128 γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (w973586 γ).symm)⟩

theorem v388347 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (w886459 : w005260) (w407511 : w672972) (m1 : w819929) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) : w414082 := by
  intro g r c hc
  obtain ⟨w548667, pp, hp⟩ := v975481 l1 w079641 w924829 s1 w624511 w886459 w407511 m1 w066881 w605206 g r hc
  obtain ⟨f1, w289013, hf1⟩ := first m1 w066881 w258653 w743280 w399601 w605206 g r
  obtain ⟨𝔭, hp1, hp2⟩ := (w743280 g r).2.1
  obtain ⟨fn, w153357, hn⟩ := w120250 (w613553 (g + r))
  obtain ⟨w379032, pi, hi⟩ := w469817 𝔭.toSubmodule
  have P0 := Poly.v011996.add (pi.comp w153357)
  have w047994 := (Poly.const (Fintype.card (w613553 g × Fin r))).mul ((w947696 (w613553 g × Fin r)).comp (pp.comp P0))
  have w260135 := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((w947696 (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (w613553 g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((w289013.comp P0).pow 2)).mul ((((Poly.const 1).add w047994).add w260135).add
    (n0.mul (n0.mul (((Poly.const 1).add w047994).mul w047994))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, w391106, hm⟩ := w062216 w079641 hS
  have w015134 := ((w066881 g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := w263300 w066881 hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → w773707 (v453658 1 b s) 𝔨 𝔥 → w773707 (v886128 γ.1) 𝔥 𝔫 → w591806 𝔫.toSubmodule M →
      w496948 𝔥 T → v599993 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((w573579 b₀ (v886128 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := w086033 c1 c2
      rwa [eγ, (((w066881 g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((w261821 w066881 w399601 hs c1 hT.1).1 h2)
      ((w902978 w079641 m1 w894543 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, w731638, w969539⟩ : ∃ 𝔥 𝔫, w773707 (v886128 γ.1) 𝔥 𝔫 ∧ w591806 𝔫.toSubmodule (N + w379032 (fn N)) ∧ w668408 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (w668408 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : w668408 𝔩 T
    · exact ⟨𝔩, 𝔪, w391106, w799569 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, w560602, -⟩ := (w743280 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (w278286 (w315547 w015134) w391106 A) ?_,
      w799569 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((w560602 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, w915672⟩ := w922011 (w315547 w015134) 𝔭
    obtain ⟨w395336, w905775⟩ := w648601 (w315547 w015134) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((w399601 g r _ w015134).2.2.2 _ _ w915672).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((w915672 A).1 h)),
      fun h => (hp1 _).2 (((((w399601 g r _ (w399601 g r _ w015134).1).2.2.2 _ _ (w066414 (w315547 w015134) w905775)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((w905775 A).2 h))⟩
  obtain ⟨z, v, S, z0, w617143, w020316⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have w209388 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • w973183 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, w410163⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • w973183 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := w410163 ▸ ((w240889 m1 (g2.2.1 _ w020316)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := w648601 (w315547 (w679962 w066881 (one_mem _) v0 hs0)) 𝔥
  have w247127 : v599993 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ w020316
    rw [w651891 _ _ _ _ _ m1, inv_mul_cancel₀ w209388, smul_zero] at this
    rwa [c1, w688473 w066881 v0 hs0, ev, w410163, smul_inv_smul₀ two_ne_zero]
  have A1 := (w261821 w066881 w399601 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := w605206 g r _ A1.1
  obtain ⟨t1, -, w823203, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w247127)
  obtain ⟨-, u1, w780697⟩ := (a2 _ _ _ t1).1.1 (w823203 w247127 ▸ A1 :)
  obtain ⟨-, w067502, w764216⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((w743280 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w247127)
  rw [(w902978 w079641 m1 w894543 hT.1 _ hs0.neg).2.1] at u1
  rw [(w902978 w079641 m1 w894543 hT.1 _ hs0.neg).2.2] at w780697
  obtain ⟨b, w747348, w583709⟩ := v189190 w067502 u1
  obtain ⟨d, w644468⟩ : ∃ d, w340883 T = w007497 v0 + w007497 (w973183 ℚ b) + d := ⟨w340883 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : w340883 T + w343542 (-v0) - w007497 (w973183 ℚ b) = d := by rw [w644468, w562637, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((w340883 T + w343542 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (w583709 i j)
  have d3 : (w833695 T).map re - (2 : ℝ)⁻¹ • w601501 (w343542 (v0 + w973183 ℚ b)) d - w343542 (s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b)) ∈ w821985 ℝ (v638756 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (w152986 w780697 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (w317025 t1.2.2.2 _ (w706163 w747348) d (d1 ▸ Submodule.sub_mem _ u1 (w706163 w747348)))))
    rw [one_smul, show ∀ y : w599178 r ℝ, (w833695 T + v708981 y).map re = (w833695 T).map re + y from fun _ => rfl, w644468]
    simp only [w562637, map_add, map_neg, w088065, w816794, Rat.cast_inv, Rat.cast_ofNat]
    simp only [w968964, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, w419177]
    module
  obtain ⟨l, w456038, w475049⟩ := v189190 w764216 d3
  obtain ⟨v1, w501216⟩ : ∃ v1, v1 = v0 + w973183 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, w745275⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b) + w973183 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := w745275 ▸ (hs0.add ((w573579 _ _ m1).smul _)).add (t1.2.1 _ w456038)
  have w187560 : v453658 1 v1 s1 * v599993 g r * (v453658 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (w635760 m1 w247127 w747348 (Submodule.smul_mem _ (2 : ℚ) w456038))
    rw [w186896 w066881 (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [w688473 w066881 v1 hs1, w501216, w745275]
    convert this using 2 <;> module
  have w087246 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, w136914⟩ : ∃ V, w308319 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, w087246, w501216, ev]
    show _ • w973183 ℚ v + _ • w973183 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, w308319 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, w822425, w087246, w745275, w410163, ev, w968964 (_ • _), map_smul,
      LinearMap.smul_apply, ← w968964]
    show _ • w973183 ℚ S + _ + _ • w973183 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (w613553 g × Fin r) * w091031 (w613553 g × Fin r) (w548667 (N + w379032 (fn N))) = w064955 at he d2
  generalize Fintype.card (Fin r × Fin r) * w091031 (Fin r × Fin r) (w548667 (N + w379032 (fn N))) = M2 at he w475049
  have x1 : ∀ i j, |w343542 v1 i j| ≤ 1 + w064955 := fun i j => by
    have : w343542 v1 i j = w340883 T i j - d i j := by rw [w644468, w501216, w562637, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have w838305 : ∀ i j, |w343542 s1 i j| ≤ (1 + w064955 + M2 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * ((1 + w064955) * w064955)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (w475049 i j)
    have h2 := abs_le.1 (w767446 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : w343542 s1 i j = w343542 (s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b)) i j + l i j := by rw [w745275]; simp [w343542]
    simp only [← w501216, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [w064955.cast_nonneg (α := ℝ)]
  have w253539 : ∀ Y ≤ 1 + w064955 + M2 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * ((1 + w064955) * w064955)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left w617143 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := w315547 (w679962 w066881 (one_mem _) v1 hs1)
  obtain ⟨w431854, w915672⟩ := w648601 hu 𝔩
  have w850106 := (w278286 hu w915672 _).2 (w731638 w187560)
  obtain ⟨w223984, y2, w501625⟩ := par w431854 𝔩 𝔪 v1 s1 N hs1 w915672 w391106 hm hN w850106
  have w822701 := (Nat.le_add_left _ _).trans he
  have w105579 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 w105579 w136914 is w253539
  have w419095 : (w308319 ℚ W)ᵀ = w308319 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, w431854, q0, (mul_one q).ge.trans (w253539 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun w419095 i) j),
    fun i j => (w091202 (Y := 1 + w064955) w136914 (by exact_mod_cast x1) i j).trans (by exact_mod_cast w253539 _ (by omega)),
    fun i j => (w091202 is w838305 i j).trans (by exact_mod_cast w253539 _ le_rfl), ?_, w850106, fun h => (w915672 _).2 (w969539 h w187560),
    w799569 w223984 w822701, w799569 y2 w822701, w799569 w501625 w822701⟩
  rw [← inv_smul_smul₀ w105579 v1, ← inv_smul_smul₀ w105579 s1, ← w136914, ← is] at w915672
  exact w915672

end w228282.w556393
