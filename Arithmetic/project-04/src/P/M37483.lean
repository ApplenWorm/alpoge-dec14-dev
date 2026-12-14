import P.M50856

noncomputable section

open Metric Set

namespace w439130.w705092.v746865
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem w557297 (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem w166840.w324861 (w727006 : v602443) {U V : w166840 X n} {J : X → ℂ} (hU : U.w712291)
    (hV : U.w575226 V J) {f : X → ℂ} (hf : U.w750543 f) : V.w750543 f :=
  ((w727006.change n X U V J hU hV).2.2.2 X id 1 (w557297 U)).2.1 f hf

private theorem w663163 {d : ℕ} (w : v506607 d) (l : Fin d) (h : w l = 1) : 1 ≤ w142498 w := by
  unfold w772194.w142498
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem w066528 {d : ℕ} (w : v506607 d) {C : ℝ} (h : ‖w‖ ≤ C) : w142498 w ≤ d * C ^ 2 := by
  unfold w772194.w142498
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem w124187 {d : ℕ} (t : ℂ) (w : v506607 d) : w142498 (t • w) = ‖t‖ ^ 2 * w142498 w := by
  simp only [w772194.w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w301153 (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem w575600 {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem w026915 : w487908 := by
  intro w727006 n d N c X _ U y κ T σ a hU hy hA v
  have mod := w727006.w998366 n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.w026923 B → B ∈ Submodule.span ℝ {B | U.w026923 B} :=
    fun h => Submodule.subset_span h
  have hα : U.w026923 U.α := mod.2.2.2.2.2.2.1
  have hψ : U.w026923 (v034202 y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (w663163 (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.w026923 B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have w123776 : U.w021741 (U.v248192 y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨w123776, (mod.2.2.2.2.2.2.2.2 _ w123776).1, fun γ => ?_⟩
  obtain ⟨hch, -, w291618⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.w354158 γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, w099323⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).v202846 :=
    w166840.w324861 w727006 hU hch (hA.w499379 γ) _ _ w291618
  have w352298 : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).v202846 :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ w291618
  have w513829 : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).v202846 := hch.2.2.2.2.1.1 _ _ w291618
  have w138407 : Differentiable ℂ (v516291 (a γ) : v506607 n → ℂ) := by
    unfold v516291
    fun_prop
  have w743556 : ∀ ζ ∈ (T γ).v202846, v516291 (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ) (T γ).v202846 :=
    (w513829.mul (w138407.differentiableOn.inv w743556)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have w175061 : ∀ ζ ∈ (T γ).v202846, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have w713276 : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨w713276, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ w713276 this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).v202846, |v034202 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨w713276, w722820⟩ := w175061 ζ hζ
    have hpos : 0 < w142498 (Y ζ) := lt_of_lt_of_le one_pos (w663163 _ l w722820)
    have w107972 : v034202 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (w142498 (Y ζ)) := by
      have hn : w142498 (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * w142498 (Y ζ) := by rw [← w124187, ← hY ζ hζ]
      rw [v034202, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr w713276)) hpos.ne']
      ring
    rw [w107972, abs_of_nonneg (Real.log_nonneg (w663163 _ l w722820))]
    exact Real.log_le_log hpos (w066528 _ (w099323 ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (w352298.zpow (Or.inl fun ζ hζ => (w175061 ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (w175061 ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [w575600 (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    w575600 (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), w301153, w301153, w301153]
  simp only [w166840.v248192, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (v034202 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end w439130.w705092.v746865
