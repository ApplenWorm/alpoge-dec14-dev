import Mathlib
import P.M07053
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876 w143928)

theorem w424650 {m : ℕ} : w093127 (1 : w427199 m ℚ) = 1 := by
  unfold w093127; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem w372331 {D : w063846} {y : w295602 D.n ℝ} : y ∈ w409063 D (w093127 1) ↔ y ∈ D.X := by
  simp [w409063, w424650]

theorem w125043 {D : w063846} {l : w427199 D.n ℚ} {y : w295602 D.n ℝ} (h : y ∈ w409063 D (w093127 l)) : y ∈ D.X := by
  simp only [w409063, Set.mem_setOf_eq] at h; exact h.1

theorem w984443 (D : w063846) (y : w295602 D.n ℝ) : 0 ≤ v376252 D y := by
  unfold w964983.v376252; exact norm_nonneg _

theorem w801086 (D : w063846) (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : 0 ≤ w225675 D k f y := by
  unfold w225675; positivity

theorem w558856 (D : w063846) (k : ℕ) (y : w295602 D.n ℝ) : w225675 D k 0 y = 0 := by
  unfold w225675; simp

theorem w420045 (D : w063846) (k : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (f - g) y ≤ w225675 D k f y + w225675 D k g y := by
  unfold w225675; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem w318152 (D : w063846) (k : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (f + g) y ≤ w225675 D k f y + w225675 D k g y := by
  unfold w225675; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem w499866 (D : w063846) (k : ℕ) (c : ℂ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (c • f) y = ‖c‖ * w225675 D k f y := by
  unfold w225675; rw [Pi.smul_apply, norm_smul]; ring

theorem w387677 (D : w063846) (a b : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D (a + b) (f * g) y = w225675 D a f y * w225675 D b g y := by
  unfold w225675
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (w984443 D y) a)]; ring

theorem w988531 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f + g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem w777502 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f - g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem w081034 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f * g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem w711145 {D : w063846} {f : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (c : ℂ) : D.w750543 (c • f) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem w399232 {D : w063846} : D.w750543 (0 : w295602 D.n ℝ → ℂ) := by
  unfold w063846.w750543
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem w778993 {m : ℕ} {S : Set (w295602 m ℝ)} {f g : w295602 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have w522939 : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have w747348 : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have w583709 : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') w522939) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem w907065 {m : ℕ} {S : Set (w295602 m ℝ)} {g : w295602 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem w013739 {m : ℕ} {S : Set (w295602 m ℝ)} {f g : w295602 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem w256400 {m : ℕ} {S : Set (w295602 m ℝ)} {f : w295602 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem w598235 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f + g) := by
  unfold w926680.v974137 at *
  exact ⟨w988531 hf.1 hg.1, w778993 hf.2 hg.2⟩

theorem w320041 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f - g) := by
  unfold w926680.v974137 at *
  refine ⟨w777502 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := w778993 hf.2 (w907065 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem w671595 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f * g) := by
  unfold w926680.v974137 at *
  exact ⟨w081034 hf.1 hg.1, w013739 hf.2 hg.2⟩

theorem w690656 {D : w063846} {l : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (c : ℂ) :
    w926680.v974137 D l (c • f) := by
  unfold w926680.v974137 at *
  exact ⟨w711145 hf.1 c, w256400 c hf.2⟩

theorem w221065 {D : w063846} {l : w427199 D.n ℚ} : w926680.v974137 D l (0 : w295602 D.n ℝ → ℂ) := by
  unfold w926680.v974137
  exact ⟨w399232, 0, 0, fun y _ => by simp⟩

theorem w695950 {D : w063846} {u : w295602 D.n ℝ → ℂ} (hu : w926680.v974137 D 1 u) (l : w427199 D.n ℚ) : w926680.v974137 D l u := by
  unfold w926680.v974137 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (w372331.mpr (w125043 hy))⟩

theorem w492203 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ} (w573381 : w380327 D Γ 1 K v)
    {γ : w473129 D.n} (hγ : γ ∈ Γ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v (v089970 γ y) = D.w825404 (v930430 D γ) y ^ K * v y := by
  unfold w380327 at w573381
  exact w573381.2 γ hγ (by rw [mul_one, one_mul]) y (w372331.mpr hy)

theorem w065893 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ} (w573381 : w380327 D Γ 1 K v) :
    w926680.v974137 D 1 v := by
  unfold w380327 at w573381; exact w573381.1

theorem w239409 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v w : w295602 D.n ℝ → ℂ}
    (w573381 : w380327 D Γ 1 K v) (hw : w380327 D Γ 1 K w) : w380327 D Γ 1 K (v + w) := by
  unfold w380327
  refine ⟨w598235 (w065893 w573381) (w065893 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := w372331.mp hy
  simp only [Pi.add_apply]
  rw [w492203 w573381 hγ hy', w492203 hw hγ hy']; ring

theorem w132465 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ}
    (w573381 : w380327 D Γ 1 K v) (c : ℂ) : w380327 D Γ 1 K (c • v) := by
  unfold w380327
  refine ⟨w690656 (w065893 w573381) c, fun γ hγ _ y hy => ?_⟩
  have hy' := w372331.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [w492203 w573381 hγ hy']; ring

theorem w263818 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} : w380327 D Γ 1 K (0 : w295602 D.n ℝ → ℂ) := by
  unfold w380327
  exact ⟨w221065, fun γ _ _ y _ => by simp⟩

theorem w299064 {D : w063846} {Z Z' : ℕ} {y : w295602 D.n ℝ} (h : Z ≤ Z') (hT : w739545 D Z y) : w739545 D Z' y := by
  unfold w739545 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have w512847 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem w587126 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → w427199 D.n ℚ} {x : w295602 D.n ℝ} (h : w783655 D y₀ t η T l x) (hT : T ≤ T') : w783655 D y₀ t η T' l x := by
  unfold w783655 w467740 at *
  obtain ⟨⟨w125360, w361782, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨w299064 hT w125360, w361782, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem w504318 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T T' k : ℕ} {f : w417289 D} (hT : w457959 D y₀ t η Γ B T k f) (h : T' ≤ T) : w457959 D y₀ t η Γ B T' k f := by
  unfold w457959 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (w587126 hx h)⟩

theorem w920373 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T k k₀ : ℕ} {f : w417289 D} {u : w295602 D.n ℝ → ℂ} (hT : w457959 D y₀ t η Γ B T k f) (hu : w380327 D Γ 1 k₀ u) :
    w457959 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold w457959 v783589 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨w671595 (w695950 (w065893 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := w492203 hu hγ (w125043 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem w119955 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T K : ℕ} {F : w417289 D} {v : w295602 D.n ℝ → ℂ} (hT : w457959 D y₀ t η Γ B T K F) (w573381 : w380327 D Γ 1 K v) (c : ℂ) :
    w457959 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold w457959 v783589 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨w690656 (w320041 (h1 i l hl y hy).1 (w695950 (w065893 w573381) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := w492203 w573381 hγ (w125043 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem w478177 (D : w063846) : D.v463352 D 1 := by
  unfold w063846.v463352 w063846.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : w427199 D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem w218927 {D : w063846} : w921278 1 (1 : w427199 D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem w831810 (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem w371462 (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem w553685 (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem w526363 (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := w371462 (2 * κ)
  have hb := w831810 ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have w055743 := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 w055743 hb hm ⊢
  nlinarith

theorem w964260 (W k k₀ κ cS w930378 : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378 + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (w930378 + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have w344415 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ w344415
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left w344415 _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have w512847 : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378 ≤ s ^ ((2 * cS + 9) * (w930378 + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ w930378 := Nat.pow_le_pow_left hb' w930378
      _ = s ^ ((2 * cS + 9) * w930378) := (pow_mul s _ w930378).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ w930378))
  have w671154 : s ≤ s ^ ((2 * cS + 9) * (w930378 + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378 + 2 ≤
      s ^ ((2 * cS + 9) * (w930378 + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (w930378 + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (w930378 + 1)) * s := Nat.mul_le_mul_left _ w344415
    rw [pow_succ]; omega
  have w354342 : ((2 * cS + 9) * (w930378 + 1) + 1) * cS ≤ (2 * cS + 10) * (w930378 + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (w930378 + 1) + 1 ≤ (2 * cS + 10) * (w930378 + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (w930378 + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (w930378 + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 w354342

theorem w910007 : w569370 := by
  intro hS hD η hη D₀ y₀ t₀ w469651 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w930378, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (w930378 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ κ f u₀ hk₀ hB hT w649543 w407711 w427139
  have w557112 : |(w825663 D.L ℤ).det| ≤ (X : ℤ) := by unfold w748115 at hBC; exact hBC.2.2.2.2.1
  have w058356 := hD' D X hn w458073 w557112
  have hSc := hS' D ι X t w458073 hn hBC w169809 Γ Y B w086161
  have w970366 : cS + 1 ≤ (2 * cS + 10) * (w930378 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have w532320 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have w982931 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have w554030 : ∀ (K κ' : ℕ) (C : ℝ) (w : w295602 D.n ℝ → ℂ), 0 < K → 1 ≤ C → w380327 D Γ 1 K w →
      (∀ y ∈ D.X, w225675 D K w y ≤ C) → ∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + K + κ' + 2) ^ w930378) y →
        w225675 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy w125360
    have w819175 : 0 < C := by linarith
    have w929843 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg w819175.le]
    have hb : ∀ y ∈ w409063 D (w093127 1), w225675 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [w499866, w929843]
      exact (inv_mul_le_iff₀ w819175).mpr (by linarith [hwb y (w372331.mp hy)])
    have := w058356 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) w086161 (w478177 D) (mul_one _) w218927 hK0
      (w132465 hw _) hb y (w372331.mpr hy) w125360
    rw [w499866, w929843] at this
    exact (inv_mul_le_iff₀ w819175).mp this
  have w893120 : ∀ y, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
      ¬ w739545 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y := by
    intro y h h'
    exact h (w299064 (Nat.pow_le_pow_left (by omega) _) h')
  have w457640 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (f i l) y ≤ 1 := by
    unfold w334057 v783589 at w649543; exact w649543
  have w977443 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [w387677]
    have a := w427139 y (w125043 hy)
    have b := w457640 i l hl y hy
    have c0 := w801086 D k₀ u₀ y
    have c1 := w801086 D k (f i l) y
    nlinarith
  have w044020 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l),
      ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
        w225675 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy w125360
    rw [w387677]
    have a := w554030 k₀ (2 * κ + 2 * cS + 3) 1 u₀ w532320 le_rfl w407711 w427139 y (w125043 hy) (w893120 y w125360)
    have b := w457640 i l hl y hy
    have c1 := w801086 D k (f i l) y
    rw [one_mul] at a
    calc w225675 D k₀ u₀ y * w225675 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have w137398 : w457959 D (w039537 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    w920373 (w504318 hT (Nat.pow_le_pow_right hsB (by omega))) w407711
  have w182151 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378 + 2) ^ cS ≤ B :=
    le_trans (w964260 (X + Y) k k₀ κ cS w930378) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have w465394 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact w526363 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, w380327 D Γ 1 (k₀ + k) v ∧
      (∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
        w225675 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, w263818, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact w977443 i l hl y hy
      · rw [w558856]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, w573381, hv1, w291978⟩ := ih (by omega)
      have w112154 := w119955 w137398 w573381 ((2 : ℂ) ^ j)
      have w998525 : w334057 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold w334057 v783589
        intro i l hl y hy
        rw [w499866, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * w225675 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, w108786, hu2⟩ := hSc (k₀ + k) _ _ w982931 w182151 w112154 w998525
      unfold v783589 at hu2
      have w625383 : ∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
          w225675 D (k₀ + k) u y ≤ E := by
        intro y hy w125360
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact w554030 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [w108786 y hy]) y hy w125360
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, w239409 w573381 (w132465 hu _), fun i l hl y hy => ?_,
        fun y hy w125360 => ?_⟩
      · by_cases w125360 : w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y
        · have h2 : w225675 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy w125360
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : w225675 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold w225675; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := w044020 i l hl y hy w125360
          have b := w291978 y (w125043 hy) w125360
          have c := w625383 y (w125043 hy) w125360
          have s1 := w420045 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := w318152 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [w499866, hn2] at s2
          have w462571 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have w087246 : (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have w105579 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 w465394
          nlinarith
      · have b := w291978 y hy w125360
        have c := w625383 y hy w125360
        have s2 := w318152 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [w499866, hn2] at s2
        have w087246 : (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, w573381, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, w573381, ?_⟩
  unfold w334057 v783589
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (w553685 κ)

end w581521.w569026
