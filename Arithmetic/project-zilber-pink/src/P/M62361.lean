import P.M55979
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w810138.w954241
open w228282.w642562.w641763 (w905812 w431217 w049437)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w579925 {G : ℕ} : Continuous (w074208 : w300491 G → w541248 G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem w814748 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w266215 : w468798.w490032) (w271599 : w166321) (w437290 : w468798.w522359) (ht : w330708)
    (w824431 : w468798.w961996) (mon : w468798.w776300) (w350338 : w468798.w455217) (w180622 : w231960) (ch : w722121) (w905648 : w660163) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981)
    (w021248 : w363719) (w616381 : w544818) (w866571 : w063082) (w902116 : w049437) : w483164 := by
  intro g r c₀ d _
  obtain ⟨c₁, w616381⟩ := w616381
  obtain ⟨c₂, g2⟩ := w182839 l1 w079641 w066881 w894543 w258653 g r
  obtain ⟨c₃, w731638⟩ := w182839 l1 w079641 w066881 w894543 w258653 (g + g) (r + r)
  obtain ⟨c₄, w902116⟩ := w902116 (g + g) (r + r) c₀
  obtain ⟨C, hC, w601501⟩ := w222432 w079641 w180622 (g + r)
  obtain ⟨c, hc⟩ := w480637 c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz w321856 => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, w295639⟩ := w197635 w321856 w079641 w924829 w367541 w030712 w266215 w271599 w437290 ht w824431 mon w350338 w066881 w894543 w021248 w866571
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, w605702⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have w974735 := fun p (hp : p ∈ S) => w427864 w321856 w894543 w021248 hp hW
  obtain ⟨s, y, n, β, w443008, T, A, b, o, σ, a, k, P0, w815496, w300802, w112801, hc0, hR, w295981, w706694, w775088, hgen, hk, hch, hE⟩ :=
    w616381 _ _ d e X h S Γ (w166090 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' w321856.size hz w321856.w511153 w321856.conn w321856.w312549
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ w499241 _ by
        rw [w408622, w605702]; exact w749539 (w321856.w683382 p hp).1 (w219098 (w974735 p hp h2).1), fun γ p hp => by
        show _ = w074208 (v089970 γ.1.1 (sym (w166090 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [w408622, up, (w117055 w079641 w066881 w894543 (w680749 w321856 w021248 γ) (w321856.w683382 p hp).1).2.2 _ (w408640 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← w605702] at w974735 hY
  have w702372 : 0 ≤ lam := by rw [w605702]; positivity
  clear w605702
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w253539 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have w583709 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have w283160 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have w456038 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have w450000 : 0 ≤ K := by linarith
  have w475049 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le w456038 w456038
  have w304212 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le w475049 w475049
  have w535527 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (w422105 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → w541248 (w354531 g r) → w541248 (g + r) := fun j v => w086876 (w899098 j) (w166090 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (w210497 j v) := fun j v => by
    simp only [F]; rw [w065360, w408622, w569490]; rfl
  have cF : ∀ j v, F j v = w074208 (up (lam + 1) (w210497 j v)) := fun j v => by rw [← sF, ((w367541 _).2.1 _).1]
  have w020604 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (w896008 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (w210497 j p.2.1) ∈ w499241 (g + r) := fun p hp h2 j =>
    w749539 (w863286 w321856 w021248 hp j) (w219098 ((w974735 p hp h2).2 j))
  have w772004 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (w210497 j (w177209 γ.1 p.2.1)) = v089970 (ρ j γ).1 (up (lam + 1) (w210497 j p.2.1)) :=
    fun p hp γ j => by
      rw [w372009 w321856 w266215 w021248 γ hp, up, up, (w117055 w079641 w066881 w894543 ((w321856.grp γ).2.2 j) (w863286 w321856 w021248 hp j)).2.2 _ (w408640 _)]
  have w236181 : ∀ i, ∀ u ∈ v017302, (w617739 s y u, β i u) ∈ S := fun i => (P0.w059037 i).2
  have hM := fun i j => w905648 (g + r) (w443008 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (w020604 j _).comp (w768494 (P0.w059037 i).1 u hu))
    (fun u hu => show sym _ ∈ w499241 _ by rw [sF]; exact mF _ (w236181 i u hu) (w815496 u hu) j) (P0.w443008 i).1 (w467776 w321856 j _)
    fun u hu => by
      rw [(P0.w443008 i).2.2 u hu, w177209, sF, cF]
      exact congrArg w074208 (w772004 _ (w236181 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := w706694 0 (mem_ball_self w112801.1)
  have r₀ := w775088 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα w962674 using (w321856.w365333 W (by linarith) _ h₀ r₀).2
  replace w962674 : ∀ j, w488775 (Real.exp V₀) (w779923 (v089970 (α j).1 (w210497 j (σ 0).1))) := fun j =>
    w006661 (w962674 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, w210497 j (σ 0).1 ∈ w982834 g r := w863286 w321856 w021248 h₀
  have s₀ : ∀ j, up (lam + 1) (w210497 j (σ 0).1) ∈ w499241 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) w583709 w283160 ((w974735 _ h₀ n₀).2 j) (w962674 j)
  have w286769 : ∀ i j (κ : w467740 (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (w210497 j (σ 0).1))
      (v089970 κ.1 (up (lam + 1) (w210497 i (σ 0).1))) → w488775 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    w006661 (w601501 _ (s₀ i) _ (s₀ j) _ _ κ _ _ w304212 (f₀ i) (f₀ j) a) fin
  have w237090 : ∀ i j, up (lam + 1) (w210497 j (β i I).1) ∈ w499241 (g + r) := fun i => mF _ (w236181 i I w056380) (w815496 I w056380)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (w210497 j (σ 0).1)) (up (lam + 1) (w210497 j (β i I).1)) := fun i j => by
    have := hE i _ (w086876 (w899098 j)) (fun v _ => w896008 _ v) (w014087 (w815024 j))
    rw [w295981] at this
    refine w554892 ?_ (s₀ j) (w237090 i j) w535527
    rw [← sF, ← sF]; exact this
  have w374330 : ∀ i, (w443008 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (w943831 0 (w443008 i) _ (by push_cast; linarith) (by linarith [(P0.w443008 i).2.1])).2
  have e2 : ∀ i j b, w113782 (fun u => w210497 j (β i u).1) b → up (lam + 1) b ∈ w499241 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (w210497 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := w032607 lam hb fun u hu => (w974735 _ (w236181 i u hu) (w815496 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (w074208 (up (lam + 1) b)) ⟨show sym _ ∈ w499241 _ by rwa [w809892 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, w809892 a1.1] at this
    exact ⟨a1, w104452 (e1 i j) (w554892 this (w237090 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((w443008 i : ℝ) - 2)]) (w374330 i))) w450000 w450000⟩
  obtain ⟨δ, hδ, -, w865852⟩ := (w021248 g r g r).2.1 _ _ (hα false) (hα true)
  have w750049 : ∀ p ∈ S, v089970 δ.1 (sym p.2.1) = w228578 (v089970 (α false).1 (w210497 false p.2.1)) (v089970 (α true).1 (w210497 true p.2.1)) :=
    fun p hp => by rw [← w865852 _ (w863286 w321856 w021248 hp false) _ (w863286 w321856 w021248 hp true), ← (w321856.w683382 p hp).2]
  have sh : ∀ t, w905812 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [w295981, w905812, w408622, v649987]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, w570428, w074350, w809400, w888237⟩ := w902116 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, w283160.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (w321856.w683382 p hp).1,
      fun γ => ⟨w680749 w321856 w021248 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, w321856.w511153.w050415 γ.1 γ.2 p hp, w638894 w321856 w266215 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := w295639 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨w112801, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := w706694 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (w321856.w365333 _ (by linarith) _ hξ (w775088 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (w117055 w079641 w066881 w894543 hδ (w321856.w683382 _ h₀).1).1
      have a2 := w731638 _ (w321856.w683382 _ h₀).1 lam _ δ hδ w583709 w283160 (w974735 _ h₀ n₀).1 (by
        rw [w750049 _ h₀] at a1 ⊢
        rw [((w021248 g r g r).1 _ _).2.2 a1]
        exact w585509 (Real.exp_pos _).le (w962674 false) (w962674 true))
      show w488775 _ (w040329 (sym (w177209 δ (a.β 0))))
      rw [w635917 w367541 δ _ (w112801.2.2 (by rw [hc0]; exact mem_ball_self w112801.1)), w295981, w408622]
      refine w006661 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, w443008, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.w059037, P0.all, P0.w668957, P0.w443008,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => w286769 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, w747348, w462446⟩ := key
      refine ⟨w905812 (lam + 1) b, w541258 (w370808 w747348) (w408640 _), ?_⟩
      refine (((w090512.add continuous_const).tendsto b).comp w462446).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, v649987]
    · have hu : (t : ℂ) * I ∈ v017302 := by simpa [v017302] using ht
      show w488775 _ (w040329 (sym (w177209 γ (F j (β i (t * I)).1))))
      rw [w635917 w367541 γ _ (show sym _ ∈  w499241 _ by rw [sF]; exact mF _ (w236181 i _ hu) (w815496 _ hu) j), sF]
      exact g2 _ (w863286 w321856 w021248 (w236181 i _ hu) j) lam _ γ hγ (le_max_of_le_right w583709) (le_max_of_le_right w283160)
        ((w974735 _ (w236181 i _ hu) (w815496 _ hu)).2 j) (w006661 a1 (le_max_left _ _))
  · have w785456 : ∀ v : w541248 (w354531 g r), sym (w086876 (w899098 j ∘ Fin.castAdd r) v) = v918804 (w210497 j v) := fun v => w065360 _ v
    obtain ⟨b, w747348, w462446⟩ := (w905648 g (w443008 i) (fun u => w086876 (w899098 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (w896008 _ _).comp (w768494 (P0.w059037 i).1 u hu))
      (fun u hu => show sym _ ∈ w499241 _ by rw [w785456]; exact (w863286 w321856 w021248 (w236181 i u hu) j).2) (P0.w443008 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg v918804 (w372009 w321856 w266215 w021248 (T i) (w236181 i u hu) j)
        rw [(w117055 w079641 w066881 w894543 ((w321856.grp _).2.2 j) (w863286 w321856 w021248 (w236181 i u hu) j)).2.1, h1] at a1
        rw [(P0.w443008 i).2.2 u hu, w177209, w785456]
        exact congrArg w074208 a1).2.2.1 rfl
    exact ⟨sym b, w747348, ((w090512.tendsto b).comp w462446).congr fun t => w785456 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (w210497 j (σ 0).1)) (v089970 (ρ j γ).1 (up (lam + 1) (w210497 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨w802905, w538570⟩ := ((ch _ k a w112801).1 _ (hch γ hγ)).2.2 _ (w086876 (w899098 j)) (fun v _ => w896008 _ v)
          (w014087 (w815024 j))
        have a2 : Eqv (2 ^ k) (sym (w086876 (w899098 j) (a.β a.c))) (sym (w086876 (w899098 j) (w177209 γ.1 (a.β a.c)))) :=
          ((ch _ k _ w802905).1 _ w538570).2.1
        rw [w065360, w065360, w635917 w367541 _ _ (w112801.2.2 (mem_ball_self w112801.1)), hc0, w295981, w408622, w569490] at a2
        have a3 : v089970 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (w177209 γ.1 (σ 0).1)) := by
          rw [w638894 w321856 w266215 γ h₀]
          exact (w117055 w079641 w066881 w894543 (w680749 w321856 w021248 γ) (w321856.w683382 _ h₀).1).2.2 _ (w408640 _)
        rw [a3, w569490] at a2
        have w560602 := (w943831 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have w531508 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine w554892 (κ := 2 ^ k) ?_ (s₀ j) (w875781 w079641 _ (s₀ j)).1 (by nlinarith)
        rw [← w772004 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact w104452 (w104452 (e1 i j) (w554892 a2 (w237090 i j) (w875781 w079641 _ (w237090 i j)).1 (w374330 i)) w450000 w450000)
          (w195675 w180622 (w554892 (w136838 (e1 i j)) (w237090 i j) (s₀ j) (by nlinarith)) (w237090 i j) (s₀ j) w475049 _)
          (by linarith) (by linarith)
    refine ⟨w286769 j j _ a1, w286769 j j _ (w136838 ?_)⟩
    have a2 := w195675 w180622 a1 (s₀ j) (w875781 w079641 _ (s₀ j)).1 w304212 (ρ j γ)⁻¹
    rwa [(w875781 w079641 _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (v089970 κ.1 b) = v089970 κ.1 (up (lam + 1) b) from
      ((w117055 w079641 w066881 w894543 hκ h1.1).2.2 _ (w408640 _)).symm] at a3
    exact w104452 a3 (w195675 w180622 (w136838 a2) a1 (s₀ false) w475049 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := w074350
    simp only [← (w321856.w683382 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, w560602, w531508⟩ =>
      ⟨a3, B, fun i j => (w560602 i j).trans (Nat.cast_le.2 this), w531508⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast w570428.trans (w422105 (n := X ^ c) (by push_cast; linarith))
    simp only [← w750049 p hp]
    exact le_trans w809400 (Submodule.span_mono fun _ ⟨a3, B, w560602, w531508⟩ =>
      ⟨a3, B, fun i j => (w560602 i j).trans (Nat.cast_le.2 this), w531508⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (w321856.w683382 p hp).2, ← (w321856.w683382 q hq).2]
    exact w888237 _ ⟨q, hq, rfl⟩

end w228282.w642562
