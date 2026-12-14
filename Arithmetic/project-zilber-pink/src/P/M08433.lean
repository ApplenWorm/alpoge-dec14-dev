import P.M18787
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G

theorem w618419 {𝔥 : Lie g} {x : v460876 g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔥) :
    Y * w343542 x = w343542 x * Y :=
  sub_eq_zero.1 (w983115 (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (w343542 x) - LinearMap.mulLeft ℝ (w343542 x)) ⊥
    (fun A hA => sub_eq_zero.2 ((w932100 A x).symm.trans ((congrArg w343542 (h A hA)).trans (w932100 x A)))) Y hY)

theorem w125382 {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    w488775 (X ^ 1) (v083616 (w733864 q z)) := fun i j => by
  have e : v083616 (w733864 q z) i j = (z i j : ℂ) / q := by simp [v083616, w733864, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem v799816 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (adm : w855555) (w361913 : w008321) (w330117 : w786714) : w171972 := by
  intro g r
  obtain ⟨e₁, h₁⟩ := w330117 g r
  obtain ⟨e₂, h₂⟩ := w361913 (w613553 g) (Fin r)
  obtain ⟨e₃, h₃⟩ := w361913 (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := w021302 (Fintype.card (w613553 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, w419551, hs₀, w573381, hs, ht, hj, -, sU, w041028⟩ h0 hγ ⟨⟨hT₁, -, w521249, -⟩, w684590⟩ hA hcomm hε w387345
  obtain ⟨P, p1, p2, w042049⟩ := h₁ 𝔥 U _ B hB hA w521249 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have w570428 : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have w838305 := up e₁ (by omega)
  have w862646 := (w570428 e₂).trans (up _ (by omega))
  have w023185 := (w570428 e₃).trans (up _ (by omega))
  have w330657 := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at w387345
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at w330657
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 w838305 w862646 w023185 w330657 w387345
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (w613553 g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) w330657
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) w330657
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast w419551) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((w824374 hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (w733864 q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : w529457 B T) => w149451 hX hg hr (P := fun j k => v083616 (P j k)) (T := T)
    (fun j k a b => by
      have : ‖v083616 (P j k) a b‖ = ‖P j k a b‖ := by simp [v083616, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((w042049 j k).1 a b).trans w838305)
    (w125382 hq w573381 (hN.trans x1)) (w125382 hq hs (hN.trans x1)) (w006661 hT.2.1 (by rwa [pow_one]))
  have hem := w478415 (fun j k => v083616 (P j k)) (v083616 (w733864 q v₀)) (v083616 (w733864 q s₀))
  have hI : w231743 ((q : ℚ) • w733864 q v₀) := by
    rw [w733864, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact w231743.map v₀
  generalize w733864 q v₀ = b₀ at ad hfb hem hI
  generalize w733864 q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ w982834 g r) (h : w810138.w668408 𝔥 (v918804 T)) =>
    w281695 l1 w894543 hT P (fun j k => w618419 (w042049 j k).2 h.2.2) (v083616 b₀) (v083616 c₀)
  have w564880 : ∀ x, w730604 (fun j k => v083616 (P j k)) (v083616 x) = v083616 (v644959 P x) := fun x => (w629108 (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ w821985 ℂ U, w730604 (fun j k => v083616 (P j k)) y = y := fun y hy => sub_eq_zero.1
    (w983115 (w730604 (fun j k => v083616 (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((w564880 x).trans (congrArg v083616 (p2 x hx)))) y hy)
  have w995028 : ∀ y, w730604 (fun j k => v083616 (P j k)) y ∈ w821985 ℂ U := fun y =>
    w983115 _ _ (fun x _ => (w564880 x).symm ▸ w756336 ℂ (p1 x)) y (w321799 y)
  have w321856 : ∀ v : w228282.w772616 g r ℝ, v708981 (v - w343542 b₀) = v708981 v - v083616 b₀ := fun v => by rw [w199307, w307899]
  have cS : ∀ (c : w599178 r ℚ) (b : w228282.w772616 g r ℚ) (v : w228282.w772616 g r ℝ),
      v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v) = v083616 c + (2 : ℂ)⁻¹ • w176804 ℂ (v083616 b) (v708981 v) := fun c b v => by
    rw [w413424, w466020, w307899, ← w307899 b, show v708981 (w601501 (w343542 b) v) = w601501 (v708981 (w343542 b)) (v708981 v) from w448506 ofRealHom _ _]
    push_cast
    rfl
  have w418882 : ∀ T, w228282.w668408 𝔮 T → w459039 (fun j k => v083616 (P j k)) (v083616 b₀) T = 0 ∧
      w367924 (fun j k => v083616 (P j k)) (v083616 b₀) (v083616 c₀) T ∈ w821985 ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have w560602 := w507199 a2
    rw [w321856] at w560602
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ w560602)
    exact ⟨by rw [g1, fix _ w560602, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (w206354 ht.2.2.2 w560602 (w995028 f)))⟩
  obtain ⟨hPQ, γ₀, b, c, w730233, eγ⟩ := (w066881 g r).2.2.1 γ hγ
  have w217862 := ((w079641 g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((w066881 g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have w694113 := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at w694113
    rwa [w694113]
  have hb := w231743.map b
  have w906234 := w231743.map c
  have w890232 : w231743 (v886128 γ₀.1) := w231743.map γ₀.1
  rw [← w730233] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ w906234 hcs
  generalize v886128 γ₀.1 = γ₁ at eγ w217862 w890232 hcomm
  obtain ⟨z0, w846178, -⟩ := (w894543 g r).1 T₀ h0.1
  have e1 := ((w894543 g r).2.1 (v918804 T₀) h0.1.2 (w340883 T₀) _ w846178).2.2.2.2 γ₁ w217862 b₁ _ hcs
  rw [z0, ← eγ, ← (w079641 (g + r)).1] at e1
  have hsy : (w833695 T₀ + v708981 (w343542 ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • w601501 (w343542 b₁) (toR γ₁ * w340883 T₀))).IsSymm := by
    refine w846178.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, w601501, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, w410163, -⟩ := (w894543 g r).2.1 _ (((w079641 g).2.2.2 γ₁ w217862).2 (v918804 T₀) h0.1.2).1 (toR γ₁ * w340883 T₀ + w343542 b₁) _ hsy
  rw [← e1] at ev w410163
  generalize v089970 γ.1 T₀ = T₁ at ev w410163 hT₁ w521249 w684590 hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : w343542 γ₁ * (w340883 T₀ - w343542 b₀) ∈ w821985 ℝ U := by
    refine w983115 ⟨⟨fun y => w343542 γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = v644959 P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [v644959, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (w042049 _ _).2]
    change w343542 γ₁ * w343542 x ∈ _
    rw [← w932100, this]
    exact w756336 ℝ (p1 _)
  have hv1 : w340883 T₁ - w343542 b₀ = w343542 γ₁ * (w340883 T₀ - w343542 b₀) + w343542 (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, w388003, w283705, w932100, Matrix.mul_sub]
    change w343542 γ₁ * w340883 T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, w850354, w585468, w156463⟩ := (h₂ N).2 U _ sU hn
    have d := w709518 l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((w890232.mul hI).add (hb.smul q)).v121055 hI) w585468
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← w321856, hv1, w413424, map_add, fix _ (w507199 hu), w307899, w564880, add_sub_add_left_eq_sub, ← w642257, ← w307899] at g1
    have s1 := w870509 w894543 (τ := v918804 T₁) hT₁.2 (w343542 (b' - v644959 P b')) hX hg' (by positivity) (w006661 w521249 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ w684590 _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(w418882 T hT).1]; rfl
    have s2 := w912094 hX (by positivity) hg hr (w006661 w850354 w862646) s1
    rw [w307899, w642257, map_sub, w077738 l (v644959 P b'), w156463 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have w291978 : w340883 T₁ - w343542 b₀ ∈ w821985 ℝ U := hv1 ▸ add_mem hu (w756336 ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, w291978, ?_⟩
  have w560602 := w507199 w291978
  have w531508 := w206354 ht.2.2.2 (p := v083616 (γ₁ * b₀ + b₁ - b₀)) (w756336 ℂ hb') (w507199 hu)
  rw [w321856] at w560602
  obtain ⟨f, hf⟩ := g2 (fix _ w560602)
  rw [cS] at a3 w410163 ⊢
  have w513829 : (v083616 γ₁)ᵀ * J (Fin g) ℂ * v083616 γ₁ = J (Fin g) ℂ := by
    have := congrArg v083616 (SymplecticGroup.mem_iff'.1 w217862)
    rwa [w728465, w728465, show v083616 (J (Fin g) ℚ) = J (Fin g) ℂ from w551462 (Rat.castHom ℂ)] at this
  have w477336 : ∀ p p' : w228282.w772616 g r ℚ, v083616 (w176804 ℚ p p') = w176804 ℂ (v083616 p) (v083616 p') := w448506 (Rat.castHom ℂ)
  have key : w833695 T₁ - (v083616 c₀ + (2 : ℂ)⁻¹ • w176804 ℂ (v083616 b₀) (v708981 (w340883 T₁))) =
      w833695 T₀ - (v083616 c₀ + (2 : ℂ)⁻¹ • w176804 ℂ (v083616 b₀) (v708981 (w340883 T₀))) +
      (2 : ℂ)⁻¹ • w176804 ℂ (v083616 (γ₁ * b₀ + b₁ - b₀)) (v708981 (w343542 γ₁ * (w340883 T₀ - w343542 b₀))) +
      v083616 ((2 : ℚ)⁻¹ • (c₁ + w176804 ℚ b₁ (γ₁ * b₀) - w176804 ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [w410163, ev, show toR γ₁ = w343542 γ₁ from rfl]
    simp only [w413424, w203413, w199307, w307899, w494560, w642257, w728465, w315169, w477336, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, w242256 w513829, w419177, Rat.cast_inv, Rat.cast_ofNat]
    module
  have w142267 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ w531508)
  rw [key] at hf ⊢
  refine add_mem w142267 (w756336 ℂ ?_)
  by_contra hn
  obtain ⟨l, w850354, w585468, w156463⟩ := (h₃ N).2 L _ w041028 hn
  have d := w709518 l _ (2 * (q * q)) (by positivity) (by
    have := (((w906234.smul q).smul q).add ((w042297 hb (w890232.mul hI)).smul q)).v121055 (w042297 hI ((w890232.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) w585468
  have s2 := w684590 _ (X ^ 3 * X ^ 14) (hem.2.v780494 l)
    (fun T hT => w912094 hX (by positivity) hr hr (w006661 w850354 w023185) (hfb T hT).2) fun T hT => w375764 w156463 _ (w418882 T hT).2
  rw [hf, map_sub, map_add, w375764 w156463 _ w142267, w375764 w156463 _ (Submodule.smul_mem _ _ (w206354 ht.2.2.2 w560602 (w995028 f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end w228282.w642562.w641763
