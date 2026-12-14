import Mathlib
import P.M03930
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978

theorem w366980 {m : ℕ} : w093127 (1 : w427199 m ℚ) = 1 := by
  unfold w093127; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem w014490 {D : w063846} {y : w295602 D.n ℝ} : y ∈ w409063 D (w093127 1) ↔ y ∈ D.X := by
  simp [w409063, w366980]

theorem w711327 {D : w063846} {l : w427199 D.n ℚ} {y : w295602 D.n ℝ} (h : y ∈ w409063 D (w093127 l)) : y ∈ D.X := by
  simp only [w409063, Set.mem_setOf_eq] at h; exact h.1

theorem w834741 (D : w063846) (y : w295602 D.n ℝ) : 0 ≤ v376252 D y := by
  unfold w964983.v376252; exact norm_nonneg _

theorem w934189 (D : w063846) (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : 0 ≤ w225675 D k f y := by
  unfold w225675; positivity

theorem w855880 (D : w063846) (k : ℕ) (y : w295602 D.n ℝ) : w225675 D k 0 y = 0 := by
  unfold w225675; simp

theorem w422843 (D : w063846) (k : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (f - g) y ≤ w225675 D k f y + w225675 D k g y := by
  unfold w225675; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem w260586 (D : w063846) (k : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (f + g) y ≤ w225675 D k f y + w225675 D k g y := by
  unfold w225675; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem w134183 (D : w063846) (k : ℕ) (c : ℂ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D k (c • f) y = ‖c‖ * w225675 D k f y := by
  unfold w225675; rw [Pi.smul_apply, norm_smul]; ring

theorem w107662 (D : w063846) (a b : ℕ) (f g : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) :
    w225675 D (a + b) (f * g) y = w225675 D a f y * w225675 D b g y := by
  unfold w225675
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (w834741 D y) a)]; ring

theorem w446580 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f + g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem w796586 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f - g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem w098262 {D : w063846} {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f * g) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem w312541 {D : w063846} {f : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (c : ℂ) : D.w750543 (c • f) := by
  unfold w063846.w750543 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem w756141 {D : w063846} : D.w750543 (0 : w295602 D.n ℝ → ℂ) := by
  unfold w063846.w750543
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem w832012 {m : ℕ} {S : Set (w295602 m ℝ)} {f g : w295602 m ℝ → ℂ}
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

theorem w952555 {m : ℕ} {S : Set (w295602 m ℝ)} {g : w295602 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem w510340 {m : ℕ} {S : Set (w295602 m ℝ)} {f g : w295602 m ℝ → ℂ}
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

theorem w836321 {m : ℕ} {S : Set (w295602 m ℝ)} {f : w295602 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem w799638 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f + g) := by
  unfold w926680.v974137 at *
  exact ⟨w446580 hf.1 hg.1, w832012 hf.2 hg.2⟩

theorem w612722 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f - g) := by
  unfold w926680.v974137 at *
  refine ⟨w796586 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := w832012 hf.2 (w952555 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem w529413 {D : w063846} {l : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (hg : w926680.v974137 D l g) :
    w926680.v974137 D l (f * g) := by
  unfold w926680.v974137 at *
  exact ⟨w098262 hf.1 hg.1, w510340 hf.2 hg.2⟩

theorem w113182 {D : w063846} {l : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} (hf : w926680.v974137 D l f) (c : ℂ) :
    w926680.v974137 D l (c • f) := by
  unfold w926680.v974137 at *
  exact ⟨w312541 hf.1 c, w836321 c hf.2⟩

theorem w691122 {D : w063846} {l : w427199 D.n ℚ} : w926680.v974137 D l (0 : w295602 D.n ℝ → ℂ) := by
  unfold w926680.v974137
  exact ⟨w756141, 0, 0, fun y _ => by simp⟩

theorem w151238 {D : w063846} {u : w295602 D.n ℝ → ℂ} (hu : w926680.v974137 D 1 u) (l : w427199 D.n ℚ) : w926680.v974137 D l u := by
  unfold w926680.v974137 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (w014490.mpr (w711327 hy))⟩

theorem w294432 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ} (w573381 : w380327 D Γ 1 K v)
    {γ : w473129 D.n} (hγ : γ ∈ Γ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v (v089970 γ y) = D.w825404 (v930430 D γ) y ^ K * v y := by
  unfold w380327 at w573381
  exact w573381.2 γ hγ (by rw [mul_one, one_mul]) y (w014490.mpr hy)

theorem w012215 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ} (w573381 : w380327 D Γ 1 K v) :
    w926680.v974137 D 1 v := by
  unfold w380327 at w573381; exact w573381.1

theorem w120244 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v w : w295602 D.n ℝ → ℂ}
    (w573381 : w380327 D Γ 1 K v) (hw : w380327 D Γ 1 K w) : w380327 D Γ 1 K (v + w) := by
  unfold w380327
  refine ⟨w799638 (w012215 w573381) (w012215 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := w014490.mp hy
  simp only [Pi.add_apply]
  rw [w294432 w573381 hγ hy', w294432 hw hγ hy']; ring

theorem w953808 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} {v : w295602 D.n ℝ → ℂ}
    (w573381 : w380327 D Γ 1 K v) (c : ℂ) : w380327 D Γ 1 K (c • v) := by
  unfold w380327
  refine ⟨w113182 (w012215 w573381) c, fun γ hγ _ y hy => ?_⟩
  have hy' := w014490.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [w294432 w573381 hγ hy']; ring

theorem w599780 {D : w063846} {Γ : Subgroup (w473129 D.n)} {K : ℕ} : w380327 D Γ 1 K (0 : w295602 D.n ℝ → ℂ) := by
  unfold w380327
  exact ⟨w691122, fun γ _ _ y _ => by simp⟩

theorem w724838 {D : w063846} {Z Z' : ℕ} {y : w295602 D.n ℝ} (h : Z ≤ Z') (hT : w739545 D Z y) : w739545 D Z' y := by
  unfold w739545 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have w512847 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem w700100 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → w427199 D.n ℚ} {x : w295602 D.n ℝ} (h : w783655 D y₀ t η T l x) (hT : T ≤ T') : w783655 D y₀ t η T' l x := by
  unfold w783655 w467740 at *
  obtain ⟨⟨w125360, w361782, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨w724838 hT w125360, w361782, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem w670574 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T T' k : ℕ} {f : w417289 D} (hT : w457959 D y₀ t η Γ B T k f) (h : T' ≤ T) : w457959 D y₀ t η Γ B T' k f := by
  unfold w457959 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (w700100 hx h)⟩

theorem w321526 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T k k₀ : ℕ} {f : w417289 D} {u : w295602 D.n ℝ → ℂ} (hT : w457959 D y₀ t η Γ B T k f) (hu : w380327 D Γ 1 k₀ u) :
    w457959 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold w457959 v783589 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨w529413 (w151238 (w012215 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := w294432 hu hγ (w711327 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem w912050 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T K : ℕ} {F : w417289 D} {v : w295602 D.n ℝ → ℂ} (hT : w457959 D y₀ t η Γ B T K F) (w573381 : w380327 D Γ 1 K v) (c : ℂ) :
    w457959 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold w457959 v783589 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨w113182 (w612722 (h1 i l hl y hy).1 (w151238 (w012215 w573381) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := w294432 w573381 hγ (w711327 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem w430001 {D : w063846} {Γ Γ' : Subgroup (w473129 D.n)} {l : w427199 D.n ℚ} {K : ℕ} {v : w295602 D.n ℝ → ℂ}
    (w573381 : w380327 D Γ' l K v) (h : Γ ≤ Γ') : w380327 D Γ l K v := by
  unfold w380327 at *
  exact ⟨w573381.1, fun γ hγ => w573381.2 γ (h hγ)⟩

theorem w235996 {D : w063846} {l : w427199 D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → w295602 D.n ℝ → ℂ)
    (h : ∀ j ∈ s, w926680.v974137 D l (F j)) : w926680.v974137 D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w691122 (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w799638 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w245482 {D : w063846} {γ : w473129 D.n} {l : w427199 D.n ℚ} (h : w277309 γ * l = l * w277309 γ) : w277309 γ * l * w277309 γ⁻¹ = l := by
  have h1 : w277309 γ * w277309 γ⁻¹ = 1 := by
    unfold w277309
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem w839546 {D : w063846} {y₀ : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ} {η : ℝ} {Γ : Subgroup (w473129 D.n)}
    {B T k m : ℕ} {f : Fin m → w417289 D} (hf : ∀ j, w457959 D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    w457959 D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold w457959 v783589 at *
  refine ⟨fun i l hl y hy => ⟨w235996 _ _ fun j _ => w113182 ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem w052067 {D : w063846} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ)
    (h : ∀ j, w225675 D k (F j) y ≤ 1) : w225675 D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold w225675 at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(v376252 D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(v376252 D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(v376252 D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem w014563 (s B κ d₀ K Y w929975 w809109 e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (w929975 + (w809109 + e₁) * w929975) + 2 * (5 ^ w929975 * 3 ^ ((w809109 + e₁) * w929975) * ((w809109 + e₁) * w929975 + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ w809109 + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ w929975 ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (w809109 + e₁) * w929975 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have w890153 : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans w890153 hB
  have w048101 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have w885552 : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have w242677 : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have w262360 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have w297935 : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have w146394 : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have w692140 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have w205450 : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ w809109 ≤ A ^ w809109 :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) w809109
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (w809109 + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ w809109 ≤ A ^ (w809109 + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have w694113 : (s : ℝ) ^ e₁ ≤ A ^ (w809109 + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have w033666 : (1 : ℝ) ≤ A ^ (w809109 + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (w809109 + e₁) := by linarith
  have w462571 : ((s : ℝ) + κ) ^ w929975 ≤ 5 ^ w929975 * A ^ m := by
    calc ((s : ℝ) + κ) ^ w929975 ≤ (5 * A ^ (w809109 + e₁)) ^ w929975 := pow_le_pow_left₀ (by positivity) hsum w929975
      _ = 5 ^ w929975 * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have w626241 : ((s : ℝ) + κ) ^ w929975 ≤ B := by
    refine le_trans w462571 ?_
    have w874173 : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with w068228 | w068228
    · have w427030 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ w929975 * A ^ m ≤ ((s : ℝ) ^ 3) ^ w929975 * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 w929975) (pow_le_pow_left₀ (by linarith) w427030 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (w929975 + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := w885552
    · have w831488 : 1 ≤ L := by linarith
      have w427030 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) w885552
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) w048101
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ w929975 * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ w929975 * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have w354342 := Real.pow_div_factorial_le_exp L w262360 (m + 1)
      rw [w242677] at w354342
      calc (5 : ℝ) ^ w929975 * A ^ m ≤ 5 ^ w929975 * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) w427030 m) (by positivity)
        _ = (5 ^ w929975 * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := w354342
  exact_mod_cast w626241

open scoped BoundedContinuousFunction

def w064103 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × w427199 D.n ℚ × w295602 D.n ℝ // w925012 D B (t p.1) p.2.1 ∧ p.2.2 ∈ w409063 D (w093127 p.2.1)}

instance w180378 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (B : ℕ) : TopologicalSpace (w064103 D t B) := ⊥

instance w020119 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (B : ℕ) : DiscreteTopology (w064103 D t B) := ⟨rfl⟩

def w334155 {D : w063846} {t : Fin 2 → w427199 D.n ℚ} {B : ℕ} (K : ℕ) (F : w417289 D) (p : w064103 D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(v376252 D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem w636952 {D : w063846} {t : Fin 2 → w427199 D.n ℚ} {B : ℕ} (K : ℕ) (F : w417289 D) (p : w064103 D t B) :
    ‖w334155 K F p‖ = w225675 D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold w334155 w225675; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def w740398 {D : w063846} {t : Fin 2 → w427199 D.n ℚ} {B : ℕ} (K : ℕ) (F : w417289 D) (C : ℝ)
    (h : ∀ p : w064103 D t B, ‖w334155 K F p‖ ≤ C) : w064103 D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (w334155 K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (w334155 K F x) (w334155 K F y); linarith [h x, h y]

theorem w886402 {D : w063846} {t : Fin 2 → w427199 D.n ℚ} {B : ℕ} (K : ℕ) (F : w417289 D) (C : ℝ)
    (h : ∀ p : w064103 D t B, ‖w334155 K F p‖ ≤ C) (p : w064103 D t B) : w740398 K F C h p = w334155 K F p := rfl

def w116954 {D : w063846} {m : ℕ} (f : Fin m → w417289 D) (a : Fin m → ℂ) : w417289 D := fun i l => ∑ j, a j • f j i l

def w124925 {D : w063846} {t : Fin 2 → w427199 D.n ℚ} {B : ℕ} (i : Fin 2) (l : w427199 D.n ℚ) (y : w295602 D.n ℝ)
    (hl : w925012 D B (t i) l) (hy : y ∈ w409063 D (w093127 l)) : w064103 D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem w190113 : w964983.w731612 → w926680.w711017 → w015983 → w864901 → w056784 → w811203 := by
  intro w740395 w178182 w771947 w285542 w957287 η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w929975, w546603, -, hA⟩ := w771947 η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w809109, w575776, -, hL⟩ := w285542 D₀ y₀ t₀ w469651 n
  obtain ⟨w335936, hM⟩ := w178182 D₀ w469651.w996675.1 n
  obtain ⟨c, w970366, w916902, hc⟩ : ∃ c : ℕ, w929975 ≤ c ∧ w809109 ≤ c ∧ 3 * (w929975 + (w809109 + (w335936 + n + 1)) * w929975) +
      2 * (5 ^ w929975 * 3 ^ ((w809109 + (w335936 + n + 1)) * w929975) * ((w809109 + (w335936 + n + 1)) * w929975 + 1).factorial) + 1 ≤ c :=
    ⟨3 * (w929975 + (w809109 + (w335936 + n + 1)) * w929975) + 2 * (5 ^ w929975 * 3 ^ ((w809109 + (w335936 + n + 1)) * w929975) *
      ((w809109 + (w335936 + n + 1)) * w929975 + 1).factorial) + 1 + w929975 + w809109, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ N z f hk hk₀ hB w951566 hf
  have hΓ : Γ ≤ D.w499190 3 := w086161.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := w740395 D
  have w156420 : ∀ y ∈ D.X, 0 < v376252 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have w344415 : 2 ≤ X + Y + 2 := by omega
  have w957186 : c < 2 ^ c := Nat.lt_two_pow_self
  have w327966 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left w344415 c
  have w465382 : w929975 ≤ k₀ := by omega
  have w394241 : (X + 2) ^ w809109 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) w809109) (Nat.pow_le_pow_right (by omega) w916902)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, w930204, w427139, w136990⟩ := hL D ι X t w458073 hn hBC w169809 B k₀ w394241
  have w700520 : w380327 D Γ 1 k₀ u₀ := w430001 w930204.1 hΓ
  have hde : v426578 D ≤ n := by
    unfold v426578 w293545
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ w335936 * Y * (k₀ + k + 1) ^ v426578 D := ⟨_, rfl⟩
  have w811973 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (w335936 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ w335936 ≤ (X + Y + k + k₀ + 2) ^ w335936 := Nat.pow_le_pow_left (by omega) w335936
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ v426578 D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ w335936 * Y * (k₀ + k + 1) ^ v426578 D ≤ (X + Y + k + k₀ + 2) ^ w335936 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (w335936 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ w809109 := ⟨_, rfl⟩
  have w311439 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have w714531 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have w169478 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have w690720 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ w809109 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 w714531)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ w929975 ≤ B := by
    have := w014563 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y w929975 w809109 (w335936 + n + 1) c (by omega) (by omega) (by omega)
      w811973 (by omega) hc hB w690720
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → w295602 D.n ℝ → ℂ), (∀ i, w380327 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F w458073 hn hBC w086161 h1 h2
  have w630199 : ∀ a, w457959 D (w039537 ι y₀) t η Γ B (B ^ c) k (w116954 f a) := fun a => w839546 (fun j => (hf j).1) a
  have w392808 : ∀ a, w457959 D (w039537 ι y₀) t η Γ B (B ^ w929975) k (w116954 f a) :=
    fun a => w670574 (w630199 a) (Nat.pow_le_pow_right hB1 w970366)
  have w649543 : ∀ j i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold w334057 v783589 at this; exact this
  have w881072 : ∀ a i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (w116954 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => w052067 a (fun j => f j i l) y (fun j => w649543 j i l hl y hy)
  have w699674 : ∀ a i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → w380327 D Γ l k (w116954 f a i l) := by
    intro a i l y hl hy
    have h := w630199 a
    unfold w457959 v783589 at h
    unfold w380327
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [w245482 hcomm] at e
  have w800715 : ∀ a i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → ∀ M : ℝ,
      (∀ y' ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * w116954 f a i l) y' ≤ M) →
        w225675 D k (w116954 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have w713276 : (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact w881072 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (w136990 Γ Y k (w116954 f a i l) _ i l w086161 hl (w699674 a i l y hl hy)).2 hk
      (isLUB_csSup w713276 hbdd)
    calc w225675 D k (w116954 f a i l) y ≤ sSup (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : w064103 D t B), ‖w334155 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [w636952]
    show w225675 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [w107662]
    have a1 := w427139 _ (w711327 p.2.2)
    have a2 := w649543 j _ _ p.2.1 _ p.2.2
    have a3 := w934189 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have w560602 := w934189 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (w064103 D t B →ᵇ ℂ),
      g = fun j => w740398 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have w043565 : ∀ (a : Fin (N + 1) → ℂ) (p : w064103 D t B),
      (∑ j, a j • g j) p = w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, w886402, w334155, w116954, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (w064103 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, w380327 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = w334155 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', w120244 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold w334155; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, w599780, fun p => by simp [w334155]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, w953808 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold w334155; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have w264864 : ∀ φ, φ ∈ V ↔ ∃ w, w380327 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = w334155 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have w910138 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, w380327 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : w064103 D t B →ᵇ ℂ) p = w334155 (k₀ + k) (fun _ _ => w) p := fun φ => (w264864 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : w064103 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(v376252 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold w334155; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (w711327 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => w951566.2 _ (hW φ).1
    choose b hb using hb
    have w058752 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := w058752.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (w064103 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have w018976 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have w723505 : ∀ i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → w225675 D k (w116954 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply w800715 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (w124925 i l y' hl hy')
      rw [w043565, w636952] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have w102386 : ∀ i l, w116954 f a i l = (m : ℂ) • w116954 f a' i l := by
      intro i l; funext y
      have w211676 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [w116954, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have w618577 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have w457640 : w334057 D t B k (w116954 f a') 1 := by
      unfold w334057 v783589; intro i l hl y hy
      have h1 := w723505 i l y hl hy
      rw [w102386, w134183, w618577] at h1
      nlinarith [w934189 D k (w116954 f a' i l) y]
    obtain ⟨v', hv', w876626⟩ := hA D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ κ (w116954 f a') u₀ w465382 hBA (w392808 a')
      w457640 w700520 w427139
    unfold w334057 v783589 at w876626
    have w347896 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : w064103 D t B, ‖w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p -
        w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (w102386 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p - w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * w334155 (k₀ + k) (fun i l => u₀ * w116954 f a' i l - v') p := by
        unfold w334155
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(v376252 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, w618577, w636952]
      exact mul_le_mul_of_nonneg_left (w876626 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : w064103 D t B, ‖w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [w043565] at h2
      have h3 := norm_sub_norm_le (w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p)
        (w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (w264864 _).mpr ⟨(m : ℂ) • v', w953808 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, w886402, w043565]
      exact hdiff p
    have w070265 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have w469865 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have w703382 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log w469865, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul w070265 hnorm (norm_nonneg _) w469865.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left w703382 w469865.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ w469865.ne', one_mul]
  have w126757 := w957287 (w064103 D t B →ᵇ ℂ) U V (min N d₀) w910138 w018976
  have w578199 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have w382661 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := w382661.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans w126757
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp w578199
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold v783589
  intro i l hl y hy
  have w579418 : ∀ y' ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * w116954 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (w124925 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [w043565] at h1
    have h2 := w636952 (k₀ + k) (fun i l => u₀ * w116954 f a i l) (w124925 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := w800715 a i l y hl hy 0 w579418
  rw [mul_zero] at h1
  have h2 : w225675 D k (w116954 f a i l) y = 0 := le_antisymm h1 (w934189 _ _ _ _)
  unfold w225675 at h2
  have hsq : 0 < √(v376252 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (w156420 y (w711327 hy)) k)
  have h3 : ‖w116954 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [w116954, Finset.sum_apply] using h3

end w581521.w569026
