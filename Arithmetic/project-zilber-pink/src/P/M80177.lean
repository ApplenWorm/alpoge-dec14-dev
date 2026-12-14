import P.M19929
import P.M80440
import P.M33726
import P.M19053
set_option autoImplicit false
noncomputable section
section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G
theorem w955820 (w367541 : w468798.w153466) (w285968 : w129794) (w924829 : w311857) (w811016 : w753698) (w393090 : w645496.w434455) (w823203 : w527224.w797926) (w941228 : w527224.w180717)
    (w436702 : w527224.w457400) : w833472 := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := w393090 g 1 one_pos R₀ hF₀.w641148 hF₀.v153197 (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.w641148))
  obtain ⟨C, k₂, hC, hT⟩ := w823203 g R₀ hF₀.w641148 hF₀.v153197
  obtain ⟨cF, k₃, hF⟩ := w941228 g R₀ hF₀.w641148 hF₀.v153197
  obtain ⟨c₂, k₄, h₂⟩ := w436702 g R₀ hF₀.w641148 hF₀.v153197
  obtain ⟨e, w405401, he⟩ := w299695.w021302 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 13) k₁)
    have w747348 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 13) k₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 13) k₃)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 13) k₄)
    refine w299695.up (w299695.v791119 (k := 13) hF₀.w641148 ?_)
    rw [w405401]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ w405401 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS w217862 hq h0 hm hb hact w684590 hε w387345
  have w831843 : ∀ τ, w810138.w668408 𝔥 τ → w810138.w496948 𝔥 τ := fun τ h => ((w811016 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (w831843 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (w217862 hx)
  obtain ⟨v, w573381⟩ := ((w924829 g 𝔥 _ (w831843 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w462446 : w488775 (B ^ (e + 1)) v := by
    refine w006661 ((hT 𝔥 _ N' v (w831843 _ a0) w573381).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at w387345
  generalize B ^ (e + 1) = X at x1 w462446 w387345
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, w533180⟩ := hF (w527224.w678029 v)
  have hw : ∀ T ∈ w982834 g r, w468798.w074208 (v918804 T) ∈ w624951 g ∧ w990159 (w468798.w074208 (v918804 T)) = w040329 (v918804 T) := fun T hT => by
    have e1 := (w367541 g).1 (v918804 T) hT.2
    exact ⟨by change sym _ ∈ w499241 g; rw [e1]; exact hT.2, congrArg w040329 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨w006661 (hS γ hγ).1 x1, w006661 (hS γ hγ).2 x1⟩) w462446 _ hm (w006661 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (w831843 _ a0) w573381).1 (le_trans (le_of_eq (by ring)) w387345) fun γ ⟨L, w247127, w187560⟩ => by
      obtain ⟨w747348, w583709⟩ := w684590 γ ⟨L, w247127.trans (by nlinarith), w187560⟩
      rw [← hact, ← (hw _ w747348.1).2]
      refine ((w533180 _ (hw _ w747348.1).1).2 X _ hX (by rw [(hw _ w747348.1).2]; exact w006661 w747348.2.2.1 x1)).2 fun p q => ?_
      refine w583709 (fun T => Φ (w468798.w074208 (v918804 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((w533180 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact w006661 hT.2.2.1 x1)).1
          (w001993.2 w462446) p q) fun T h => ?_
      rw [(w533180 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (w831843 _ (hq T h)) w573381).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (w811016 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((w285968 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (w831843 _ a0) w573381).2.2.2.1 _ (key τ hτ))⟩)
end w228282.w642562.w641763
end
section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G
theorem w173721 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (adm : w855555) (w361913 : w928044) (w330117 : w312246) : w155141 := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := w330117 g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := w361913 (w613553 g) (Fin r) R₀ hF₀.w641148 (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := w361913 (Fin r) (Fin r) R₀ hF₀.w641148 (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := w299695.w021302 (Fintype.card (w613553 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 11) k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 11) k₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 11) k₃)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 11 hF₀.v153197)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 11 hF₀.r)
    refine w299695.up (w299695.v791119 (k := 11) hF₀.w641148 ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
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
end
section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G
theorem w678218 (c₀ p R₀ : ℕ) (hR₀ : w299695.w524132 R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ w299695.E 1 R₀ ∧ c ≤ w299695.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := w527224.w532824 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have w866059 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := w299695.w021302 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₂)
    refine w299695.up (w299695.v791119 (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₂)
    refine w299695.up (w299695.v791119 (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun Y Z R hY w079372 w462446 => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le w462446
  set E := Real.exp Z with w745764
  have w459613 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have w400209 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 w079372
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with w513829
  have w087246 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have w847787 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have w307765 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 w847787
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have w105579 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have w153466 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ w400209
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp w307765, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul w105579 w153466 (Nat.cast_nonneg _) (by positivity)
  have w560602 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 w847787, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, w560602.trans ?_, w560602.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul w462446 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ w307765, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ w400209 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (w866059.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem w618085 (w066881 : w867821) (w399601 : w573018) (w605206 : w537219) (ms : w162501) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : w387038 (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ w299695.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w228282.w496948 𝔩 T → w228282.w668408 𝔩 T → w117227 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, w420888 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.w641148 hF₀.v153197 hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, w431854, a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, w506672, w970436⟩ := he 𝔩 T N h1 h2 h4
  have hα : v879467 (v453658 1 (w733864 q v₀) (w733864 q s₀)) := (((w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (v453658 1 (w733864 q v₀) (w733864 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have w606059 : w810138.w773707 (v453658 1 (w733864 q v₀) (w733864 q s₀)) w431854 𝔩 := w142267
  have w747348 := (((w399601 g r _ (w399601 g r _ hα).1).2.2.2 𝔩 w431854 fun A => by
    rw [w606059, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨w583709, -, w462446, -⟩ := (w605206 g r T h1.1).2.2.1 w431854 w747348.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast w560602 i j, fun i j => by exact_mod_cast w531508 i j, w583709,
    w462446 (w955566 h3) ▸ w606059, w595379, w506672, w970436⟩
theorem w339109 (red : w568317) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w158765 : w527224.w758923) (w180622 : w527224.w231960) (w066881 : w867821) (w894543 : w907858) (w743280 : w008834)
    (w399601 : w573018) (w605206 : w537219) (ms : w162501) (w194719 : w583561) (w375114 : w007145) (w744003 : w232782) (w798515 : w420713) (w361913 : w928044) : w837830 := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, w418967⟩ := red g R₀ hF₀.w641148 hF₀.v153197
  obtain ⟨_, -, hE⟩ := w180622 (g + r)
  obtain ⟨w010438, k₂, hB⟩ := w375114 g r R₀ hF₀
  obtain ⟨w316332, k₃, hR⟩ := w744003 g r c hc _ (hF₀.up 1) k₁
  obtain ⟨w717726, k₄, hM⟩ := w618085 w066881 w399601 w605206 ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, w405401, s1, s2⟩ := w798515 g r R₀ hF₀
  obtain ⟨w164545, w020633, hC⟩ := w361913 (w613553 (g + r)) (w613553 (g + r)) R₀ hF₀.w641148 (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, w350689⟩ : ∃ a, a = 2 * (w010438 + 1) * w316332 + 2 * w717726 := ⟨_, rfl⟩
  obtain ⟨a3, w773225⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have w465851 : a3 ≤ w299695.E 27 R₀ := (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) k₂)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) (w732858 k₃))
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) (w732858 k₄))
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) w405401)
    refine w299695.up (w299695.v791119 (k := 26) hF₀.w641148 ?_)
    rw [w773225, w350689]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  obtain ⟨m, c1, w451063, w057255, hp⟩ := w678218 c₀ ((a3 + 2) * w164545) (w299695.E 27 R₀) (hF₀.w641148.E 27) (w299695.w718892 27 k₀) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) k₂)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) (w732858 k₃))
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) (w732858 k₄))
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) w405401)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 26) w020633)
    refine w299695.up (w299695.v791119 (k := 26) hF₀.w641148 ?_)
    rw [w773225, w350689]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  obtain ⟨c2, k', h2⟩ := w299695.w021302 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 28) w465851)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 28) (w732858 w451063))
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 28) (w732858 w057255))
    refine w299695.up (w299695.v791119 (k := 28) hF₀.w641148 ?_)
    rw [k']
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb w079372 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ w405401 w020633 w465851 w451063 w057255 k' hF₀
  obtain ⟨w747348, w583709, w462446⟩ := D.base
  have hY := D.two
  have w081952 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, w087246, ht, w105579, w358612, w862949⟩ := hp Y Z a.R hY w079372 w462446
  have w459613 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w838305 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ w081952 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at w358612 w862949 x1 w838305
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 w079372).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := w824374 hX k
    have h3 := w824374 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have w872992 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨w966260, n1, w570428⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (w824374 hX a1))⟩
  have w074350 := st _ _ (e + 1) (st w966260 _ (e + 1) w570428)
  rw [← w773225] at w074350
  have w809400 := (w872992 w966260).1
  have w888237 := (w872992 ((w966260 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [w583709, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, w905812 lam (a.β (j / Q)) ∈ 𝒯 ∧
      w591806 (w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (j / Q))))).toSubmodule (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : w467740 (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ w117227 (w902915 ⊥ (w905812 lam (a.β (j / Q)))) N ∧ w419489 γ ∧ w488775 w966260 γ.1 ∧
        w488775 w966260 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, w420888 w966260 q v₀ s₀ 𝔥 U L (w902915 ⊥ (v089970 γ.1 (v089970 δ.1 (w905812 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have w221876 := w747348.1
    obtain ⟨m1, N, w934913, w491136⟩ := D.w596958 j Q q0 (hj.le.trans w087246) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := w147106 w367541 w030712 w747348 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (w177209 δ (a.β a.c)))
      (sym (w177209 δ (a.β (j / Q)))) := w158765 _ _ ok _ hball
    have w579066 : sym (w177209 δ (a.β a.c)) ∈ w499241 _ := ok.2.2 (mem_ball_self w221876)
    have w247127 : w177209 δ (a.β (j / Q)) ∈ w624951 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ w579066).2.2.2 _ w247127).2
    have w694113 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (w583709 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, w780697⟩ := hB lam _ w247127
    have w991243 := (w780697 (X ^ 2) (by linarith) (by linarith [D.sz]) (w006661 w694113 (by linarith))).2
    rw [(hB lam _ (w747348.2.2 hball)).2.1 δ hδ] at u1 w991243
    obtain ⟨γ, hγ, hr⟩ := (w894543 g r).2.2.2.2.2.2 c w418967 _ u1
    have up : (X ^ 2) ^ w010438 ≤ (X ^ 2) ^ (w010438 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (w010438 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨w006661 w991243.1 up, w006661 w991243.2.1 up, w006661 w991243.2.2 up⟩ hγ hr
    have w285731 : ((X ^ 2) ^ (w010438 + 1)) ^ w316332 ≤ w966260 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have w630743 := (w194719 g r _ (D.mem m1)).2.2.2 δ hδ
    have w082772 := (w194719 g r _ u1).2.2.2 γ hγ
    have w617143 := ((w399601 g r _ ((w066881 g r).2.2.1 γ hγ).1).2.2.2 _ _ w082772).1 γ rfl N
      (((w399601 g r _ ((w066881 g r).2.2.1 δ hδ).1).2.2.2 _ _ w630743).1 δ rfl N w934913)
    have ad := (w194719 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((w743280 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad w617143
    have hG' := hG.mono (show (N + 2) ^ w717726 ≤ w966260 by
      have : ((N : ℝ) + 2) ^ w717726 ≤ w966260 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * w717726 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have w905775 : (w966260 : ℝ) ≤ ((w966260 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 w809400
    exact ⟨m1, w799569 (s2 _ γ _ _ (w006661 g1 (w285731.trans w905775)) (w006661 g2 (w285731.trans w905775)) w082772
      (w799569 (s1 _ _ _ _ _ _ _ _ hG') (w872992 w966260).2)) (w872992 _).2, N, γ,
      (w491136.trans w105579).trans (pow_le_pow_right₀ w081952 (by omega)), w934913, hγ, w006661 g1 w285731, w006661 g2 w285731, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, w780697⟩ := (hC (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => w780697 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, w780697 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ w164545 w074350)) (Real.exp_pos _).le).trans w862949)
  obtain ⟨w271445, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (w271445 / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨w207706, w816711⟩ := Finset.mem_filter.1 hj0
  obtain ⟨w456038, -, N, γ, w475049, w303567, w824431, w353047, w629055, q, v₀, s₀, 𝔥, U, L, w839076⟩ := key j (Finset.mem_range.1 f1)
  have w383179 : (w966260 : ℝ) ≤ (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (w809400.trans w888237)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), w456038,
    LieSubalgebra.toSubmodule_injective (f2.trans w816711.symm), N, _, γ, w475049, w074350.trans w838305, w303567,
    (key w271445 (Finset.mem_range.1 w207706)).2.1, w824431, w006661 w353047 w383179, w006661 w629055 w383179, _, _, _, _, _, _, w839076.mono (w809400.trans w888237)⟩
end w228282.w642562.w641763
end
section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G
theorem w083467 (en : w527224.w571978) (w079641 : v972529) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w180622 : w527224.w231960) (ch : w527224.w722121) (prop : w527224.w834153) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w399601 : w573018) (w194719 : w583561) (w375114 : w007145) (fix : w719271) (adm : w855555) (c1 : w833472) (c2 : w155141) (w646523 : w837830) (w226472 : w806851) :
    w825537 := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.w641148 hF₀.v153197
  obtain ⟨_, -, w745764⟩ := w180622 (g + r)
  obtain ⟨w010438, k₂, hB⟩ := w375114 g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨w929975, w405401, hA⟩ := w646523 g r c₀ R₀ hF₀ k₀
  obtain ⟨c, w020633, hc⟩ := w527224.w557516.w642071 (((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) w929975
  refine ⟨c * w929975, (by
    have w277002 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 29) k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) k₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) k₃)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) k₄)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) w405401)
    have w623347 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 29 hF₀.s)
    refine w299695.up (w299695.v791119 (k := 29) hF₀.w641148 ?_)
    rw [w020633, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible exact w623347 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ w405401 w020633 hF₀
  have hY := D.two
  obtain ⟨w079372, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, w264725⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb w079372
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, w793874, N, N', γ, hN, hN', w712974, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := w264725 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], w712974, w793874 ▸ hSp,
    w226472 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨w112801, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have w186242 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (w527224.w557516.w217594 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ w929975 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := w827082 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY w186242 hN' eB
  obtain ⟨n, n1, w570428⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (w010438 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le w186242 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (w010438 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum w186242 hN' hW hP
  have x1 : B ≤ B ^ (w010438 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w838305 : C * B ^ w010438 * 1 ≤ B ^ (w010438 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right w583709 (by positivity)
  have w862646 : B ^ w010438 ≤ B ^ (w010438 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have w942729 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (w010438 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans w570428
  obtain ⟨γ₀, p0⟩ := w193330 w066881 hγ
  obtain ⟨δ₀, p1⟩ := w193330 w066881 hδ
  have pp := p0.mul w079641 w066881 p1
  have w420184 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ w624951 (g + r) := fun t ht =>
    w112801.2.2 (closedBall_subset_ball (by linarith [w112801.1]) ht)
  have w579066 := w112801.2.2 (mem_ball_self w112801.1)
  have w513829 : w488775 (Fintype.card (w613553 (g + r)) * (Fintype.card (w613553 (g + r)) * (N' * Real.exp Y) * N'))
      (w990159 (w177209 (γ * δ) (a.β a.c))) := by
    rw [((w367541 _).2.2.2 δ _ w579066).2.2.2 γ, ((w030712 _).2.2 γ).2 _ ((w367541 _).2.2.2 δ _ w579066).2.1, hc0]
    exact w267958 (w267958 (w001993.2 g1) hb) (w001993.2 g2)
  have z0 : ∀ t ∈ P, w228282.w668408 (w902915 ⊥ (v089970 (γ * δ).1 (w905812 lam (a.β t₀)))) (v089970 (γ * δ).1 (w905812 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := w264725 t ht
    obtain ⟨a3, w560602⟩ := w353548 w079641 w066881 w258653 hγ hδ (D.mem a1)
    obtain ⟨w531508, w142267⟩ := w353548 w079641 w066881 w258653 hγ hδ (D.mem hT₀)
    rw [w560602, w142267]
    exact w401532 w079641 w066881 w399601 hγ ((w194719 g r _ w531508).2.2.2 γ hγ) (by rw [w793874, ← a2]; exact (w194719 g r _ a3).1)
  rw [← (w353548 w079641 w066881 w258653 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp w513829 z0 hG
  generalize γ₀ * δ₀ = w568087 at pp
  have pc : ∀ ω, v747052 (w419497 κ ρ ω) (w419497 w568087 π ω) := fun ω => (pp.mul w079641 w066881 (D.w462907 ω)).mul w079641 w066881 (pp.v308409 w079641 w066881)
  have w986238 : ∀ ω, v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀))) = v089970 κ.1 (v089970 (ρ ω).1 (w905812 lam (a.β t₀))) := fun ω => by
    rw [← (w353548 w079641 w066881 w258653 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (w353548 w079641 w066881 w258653 pp.1 (D.w462907 ω).1 (D.mem hT₀)).2,
      w527224.w155121, inv_mul_cancel_right]
  have w503436 : ∀ w ∈ w624951 (g + r), Eqv (3 * 2 ^ k') (sym (w177209 κ (a.β a.c))) (sym w) → w529457 (B ^ w010438) (w905812 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B w747348 (D.sz.trans w462446) (w006661
      ((((w745764 _ ((w367541 _).2.2.2 κ _ w579066).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ w513829) w623347)⟩
  have up : ∀ T : w300491 (g + r), w529457 (B ^ w010438) T → w529457 (B ^ (w010438 + 1)) T := fun T h =>
    ⟨h.1, w006661 h.2.1 w862646, w006661 h.2.2.1 w862646, w006661 h.2.2.2.1 w862646, w006661 h.2.2.2.2 w862646⟩
  have w024866 : ∀ i j, Differentiable ℂ fun w : w541248 (g + r) => w905812 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : w541248 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have w684590 : ∀ ω, v968609 A (c₁ + 1) ω → w529457 (B ^ w010438) (v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀)))) ∧
      w929671 (w902915 ⊥ (v089970 κ.1 (w905812 lam (a.β t₀)))) (B ^ (w010438 + 1)) ((1 / 4) ^ n)
        (v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a w112801).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, w624511⟩ := ((ch _ k' a w112801).1 _ s1).2.2 _ _ ((w030712 _).2.2 κ).1 fun v w573381 => ((w367541 _).2.2.2 κ v w573381).2.1
    have w247127 := ((w367541 _).2.2.2 (ρ ω) _ (w420184 t₀ hball)).2.1
    rw [w986238, ← (hB lam _ (w420184 t₀ hball)).2.1 _ (D.w462907 ω).1, ← (hB lam _ w247127).2.1 κ pp.1]
    have w886459 := w503436 _ ((w367541 _).2.2.2 κ _ w247127).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) w624511
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨w886459, up _ w886459, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (w905812 lam w)) M P s2 (hF _ w024866) w624511
      (fun w hw he => hM _ (up _ (w503436 w hw he))) (fun t ht => ⟨(w264725 t ht).1, h0 _ (by
        rw [w527224.w282922, (hB lam _ (w420184 t (w264725 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, v968609 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (w684590 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, v834731] at v1
  have s0 : w228282.v918804 (v089970 κ.1 (w905812 lam (a.β t₀))) ∈ w499241 g := v1.1.right
  have F := w527224.w219868 w079641 D.pure fun _ => w568087
  have hm : ∀ T ∈ 𝒯, (fun _ => w228282.v918804 (v089970 κ.1 T)) ∈ w527224.v481252 (fun _ => w568087) '' ((fun T _ => w228282.v918804 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.v918804 w079641 w066881 w894543 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (w419497 κ ρ) (w419497 w568087 π) _ A _ _ N' 𝔥 _ _ F D.gen (w747348.trans x1) (w810668.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (w684590 ω (wd ω hω)).1
      have a3 : w228282.v918804 _ ∈ w499241 g := a1.2
      rw [(pc ω).v918804 w079641 w066881 w894543 v1.1] at a2 a3
      have w560602 := (hE _ s0).1 (w419497 w568087 π ω)
      exact ⟨w001993.1 (w006661 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (w560602 x).le) w838305),
        w001993.1 (w006661 (((hE _ a3).2.2.2 _ s0).1 _ 1 (w154094 ℝ (w419497 w568087 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← w560602, Matrix.mulVec_mulVec, w886952, Matrix.one_mulVec]) w838305)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).v918804 w079641 w066881 w894543 v1.1) (fun ω ⟨L, a1, a2⟩ => (w684590 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (w942729 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (w747348.trans x1) (w810668.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (w684590 ω (wd ω hω)).2
    (by rw [w986238]; exact pu _ (hm _ (D.w006465 ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.w006465 ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact w618419 hx (pu τ hτ).2.2) (by positivity) (w942729 _ (Nat.le_add_left _ _))
  have a2 := w401532 w079641 w066881 w399601 (pp.v308409 w079641 w066881).1 (w066414 κ ((w194719 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [w986238, ← (w353548 w079641 w066881 w258653 (pp.v308409 w079641 w066881).1 pp.1 (D.mem (D.w006465 ω _ hT₀))).2, inv_mul_cancel, v834731] at a2
end w228282.w642562.w641763
end
