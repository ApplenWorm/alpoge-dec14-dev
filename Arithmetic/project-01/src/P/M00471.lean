import P.M06148
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w963817 (w079641 : v972529) (β α : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (β * α).1 τ = v089970 β.1 (v089970 α.1 τ) := by
  obtain ⟨a1, a2, -, w560602⟩ := w079641 g
  rw [a1, a1, a1, Submonoid.coe_mul, w231131]
  exact ((w560602 _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem v834731 (w079641 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(w079641 g).1, show v886128 (1 : w467740 g).1 = 1 from w081574 (R := ℚ)]; exact ((w079641 g).2.2.1 τ).1
theorem w478986 {G : Type} [Group G] (α : w467740 g) (ρ : G →* w467740 g) (γ : G) : w419497 α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem w785669 {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    w046834 K c q → w046834 K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem w920146 {τ : w300491 g} {Y Y' : ℝ} (h : Y ≤ Y') : v721114 τ Y → v721114 τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem w075585 {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem w630870 {x : w662671 g ℤ} (h : w385141 4 (x - 1)) : ∃ z : w662671 g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem w326220 {G : Type} [Group G] (σ σ' : G →* w467740 g) (h : ∀ γ, w217070 4 (σ γ).1 1) (h' : ∀ γ, w217070 4 (σ' γ).1 1)
    (y : w662671 g ℤ) : w619806 fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := w630870 (w123229 _ (h γ))
  obtain ⟨q, hq⟩ := w630870 (w123229 _ (w506522 _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, w027128, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (w395834 : w864606) (gp : v508713) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G)
    (y : w662671 g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, w217070 4 (σ γ).1 1) → (∀ γ, w217070 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → w488775 (Real.exp Y ^ c₁) y → w681938 σ A (Real.exp Y ^ c₁) → w681938 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ w219439 → ∀ v v' : w662671 g ℤ, ((∀ γ, w385141 l (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ * v - v' * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹))) →
        l ∣ m) → w046834 K c fun γ => w385141 l (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ * v - v' * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, w395834⟩ := w395834 g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := w021302 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 w066881 => ?_⟩
  obtain ⟨b, -⟩ := w395834 G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨w219439, n1, w570428, w074350⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (w326220 σ σ' f f' y) (hB.trans (w962675 hB _))
    fun k γ hw => w006661 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * w219439, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul w066881 w570428 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (w074350 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (w785669 (fun _ k => k) (by omega))

theorem w750059 (en : w793860) (w902116 : w641763) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ),
    w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, w261936 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → v721114 (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, w902116⟩ := w902116 g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, w643958, N, h1, h2, h3, h4⟩ := w902116 G ρ 𝒯 A a τ₀ Y D hb
  refine w920146 ?_ (en G ρ 𝒯 𝔥 w643958 N D.w002935 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have w911673 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem v818318 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := w021302 C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem w705567 : w360896 := fun w079641 w811016 w180622 _ w395834 w823203 gp r2 en w902116 w295277 g c₀ => by
  obtain ⟨C, hC, w180622⟩ := w180622 g
  obtain ⟨_, -, w823203⟩ := w823203 g
  obtain ⟨c₁, sz⟩ := v818318 C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin w395834 gp g c₁ c₂
  obtain ⟨c₄, w750059⟩ := w750059 en w902116 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 w673979 => ?_⟩
  have D' := (w295277 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (w295277 g).2 α _ ha.1.1
  obtain ⟨w643958, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (w823203 𝔥 _ N v ((w811016 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α w643958 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := w075585 D'.two
  obtain ⟨w617143, -, w209388, w574720⟩ := sz _ hE
  have m0 := D.w002935.mem _ D.base.2.2.2.1 false
  have m1 := (w982188 w079641 α m0).1
  have hb' := w006661 hb le
  have w236842 : ∀ γ : w467740 g, Eqv (Real.exp (Y + 1)) (v089970 α.1 (τ₀ false)) (v089970 γ.1 (v089970 α.1 (τ₀ false))) → _ := fun γ h =>
    (((w180622 _ m1).2.2.2 _ (w982188 w079641 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : w681938 (w419497 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨w006661 (w236842 _ (D'.eq x hx false)).1 w209388, w006661 (w236842 _ (D'.eq x hx false)).2 w209388⟩
  have e : ∀ γ, (w419497 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, w729119]; rfl
  have w067630 : w488775 (Real.exp (Y + 1) ^ c₁) (w411305 ((w419497 α (ρ false) T).1 - 1)) := by
    refine w006661 (w874914 (w083196 (w236842 _ ?_).1 w136660)) w574720
    have k := (((w180622 _ m0).2.2.2 _ (w982188 w079641 _ m0).1).2 _ (by linarith [w075585 hY]) hT).2.1 _ le
    have := (((w180622 _ m0).2.2.2 _ (w982188 w079641 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← w963817 w079641 _ _ m0, w478986, inv_mul_cancel_right, w963817 w079641 _ _ m0]
  refine (r2 G _ _ A _ T w643958 N _ D'.w002935 D.gen (hE.trans w617143) sh w067630 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((w811016 g _).2.1 w643958 ha'.1).1 hp' (hN.trans (le.trans w617143))).imp
    (fun h => g1 _ (w920146 (up hY (by omega)) (w750059 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ w643958 ha' h)))
    fun ⟨m, w456038, w475049, w303567⟩ => ?_
  · simpa [w478986] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * w596642 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : w467740 g, w154094 ℤ γ = γ.1 := fun γ => by ext; simp [w154094]
    have := w929157 α _ w673979
    rwa [w919917, z, z] at this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := fin G _ _ A _ _ K m D.gen (D'.w002935.four false) (D'.w002935.four false) D'.two
      (hE.trans w617143) w067630 sh sh w456038 w475049
    refine ⟨w219439, n1, w570428.trans (Real.exp_le_exp.2 ?_), fun l hl hd => w785669 (fun γ h => ?_) (by omega)
      (w074350 l hl hd _ _ fun h => w303567 l fun γ => by simpa only [w696869] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [w696869, e, ← w272353]
      convert w307545 (w899084 (w416691 α) h) (w416691 α⁻¹) using 1
      generalize w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) w416691 α * x * w107333 α * v * w416691 α⁻¹ - w416691 α * v * w107333 α * x * w416691 α⁻¹

theorem w261492 : w172558 := fun w079641 w811016 w180622 _ w395834 w823203 gp w249014 r1 en w902116 w295277 g c₀ => by
  obtain ⟨C, hC, w180622⟩ := w180622 g
  obtain ⟨_, -, w823203⟩ := w823203 g
  obtain ⟨c₁, sz⟩ := v818318 C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin w395834 gp g c₁ c₂
  obtain ⟨c₄, w750059⟩ := w750059 en w902116 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN w841755 cl q0 w087246 ne => ?_⟩
  let β : Bool → w467740 g := fun j => cond j (α * κ⁻¹) α
  have D' := (w295277 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (w295277 g).2 α _ ha.1.1
  obtain ⟨w643958, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (w823203 𝔥 _ N v ((w811016 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α w643958 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := w075585 D'.two
  have w745764 : 1 ≤ Real.exp Y := by linarith [w075585 hY]
  obtain ⟨w617143, w020316, w209388, -⟩ := sz _ hE
  have m0 := D.w002935.mem _ D.base.2.2.2.1
  have m1 := D'.w002935.mem _ D'.base.2.2.2.1
  have mb' := (w982188 w079641 α w841755).1
  have mk := (w982188 w079641 κ w841755).1
  have w779527 : v089970 (α * κ⁻¹).1 (v089970 κ.1 b) = v089970 α.1 b := by rw [← w963817 w079641 _ _ w841755, inv_mul_cancel_right]
  have hb' := w006661 hb le
  have w747348 := (((w180622 _ (m1 false)).2.2.2 _ mb').2 _ w745764 ((((w180622 _ (m0 false)).2.2.2 _ w841755).2 _ w745764 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have w105579 := (((w180622 _ (m0 true)).2.2.2 _ mk).2 _ w745764 w087246).2.2.2.1 (α * κ⁻¹)
  rw [w779527] at w105579
  have w583709 := w006661 ((((w180622 _ mb').2.2.2 _ (m1 true)).2 _ w745764
    (((w180622 _ (m1 true)).2.2.2 _ mb').2 _ w745764 w105579).1).2.2.2.2.1 _ w747348)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have w236842 : ∀ j, ∀ x ∈ A, ∀ B, w488775 B (w040329 (v481252 β τ₀ j)) → _ := fun j x hx B h =>
    (((w180622 _ (m1 j)).2.2.2 _ (w982188 w079641 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, w681938 (w419497 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨w006661 (w236842 false x hx _ hb').1 w209388, w006661 (w236842 false x hx _ hb').2 w209388⟩
    · exact ⟨w006661 (w236842 true x hx _ w583709).1 w020316, w006661 (w236842 true x hx _ w583709).2 w020316⟩
  have w995636 : (fun _ => v089970 α.1 b) ∈ closure (v481252 β '' 𝒯) := by
    have co : ContinuousOn (v481252 β) {τ | ∀ j, τ j ∈ w499241 g} := continuousOn_pi.2 fun j => by
      simp only [v481252, (w079641 g).1]
      exact ((w079641 g).2.2.2 _ ((w079641 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (v089970 κ.1 b) b) (by rintro (_ | _); exacts [w841755, mk])).mono
      D.w002935.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact w779527.symm
  have hs' : v481252 β s ∈ v481252 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ w643958 N _ ((w249014 g).2 G _ _ D'.w002935).1 D.gen (hE.trans w617143) sh ⟨w995636, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.w002935.mem _ hs'⟩ ((w811016 g _).2.1 w643958 ha'.1).1 hp' (hN.trans (le.trans w617143)) fun h => ne ?_).imp
    (fun h => g1 _ (w920146 (up hY (by omega)) (w750059 G _ _ A _ _ _ D' hb' _ hs' w643958 ha' h)))
    fun ⟨m, w456038, w475049, w303567⟩ => ?_
  · have : v089970 (κ * α⁻¹).1 (v089970 (α * κ⁻¹).1 (s true)) = v089970 (κ * α⁻¹).1 (v089970 α.1 (s false)) := congrArg _ h
    rwa [← w963817 w079641 _ _ (D.w002935.mem s hs _), ← w963817 w079641 _ _ (D.w002935.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, v834731 w079641] at this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := fin G _ _ A 1 _ K m D.gen (D'.w002935.four true) (D'.w002935.four false) D'.two
      (hE.trans w617143) (w006661 w136660 (by linarith)) (sh true) (sh false) w456038 w475049
    refine ⟨w219439, n1, w570428.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => w785669 (fun γ h => ?_) (by omega)
      (w074350 l hl hd _ (w416691 (α * κ⁻¹) * v' * w416691 (α * κ⁻¹)⁻¹) fun h => w303567 l _ fun γ => by
        simpa only [mul_one, ← w027128] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : w416691 (w419497 (β true) (ρ true) γ) * 1 * w416691 (w419497 (β false) (ρ false) γ)⁻¹ =
          w416691 (α * κ⁻¹) * w416691 (ρ true γ * κ * (ρ false γ)⁻¹) * w416691 α⁻¹ := by
        simp only [mul_one, ← w027128, w478986, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert w307545 (w899084 (w416691 (α * κ⁻¹)) h) (w416691 α⁻¹) using 1
      generalize w416691 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) w416691 δ * x * w107333 α * v * w416691 α⁻¹ - w416691 δ * v' * w107333 δ * x * w416691 α⁻¹

end w810138.w527224.G
