import P.M83199
import P.M29472
import P.M86060
import P.M85998
import P.M62440

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w439130.w705092.w151119
open w541206 w541206.v476208 w202054 w117095 w482357 w800487

private theorem w909474 {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem w251377 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : w371391 k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem w270321 : w040815 := by
  intro cells w134777 position w003732 w105413 w183245 w150752 δ Δ hδ hΔ F _ _ G x hG w387345 hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, w764872, hreg⟩ :=
    w195457 w134777 position G x hG w387345 hx hx0
  have w651051 : v110816 X = v110816 X₀ := by
    simpa only [w909474] using (hreg F (RingHom.id F)).1
  have hA : w742906 (w236986 δ) (v110816 X) := by
    rw [w651051]
    exact w037524 cells w134777 w003732 w105413 w183245 hδ hpos
  have hg : 0 < w236986 δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha w772044 => w790828 w134777 position w150752
    (fun h => w351362 w134777 w003732 w105413 h) hδ hΔ hG w387345 hx hx0 hX w a hw ha w772044, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, w553929, hCe, w050874⟩ := (cells.w930249.w811665 F (w236986 δ) (v110816 X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, w466334⟩ := w056804 cells C w553929 hCe w050874 v ι μ hι
  set w062847 : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have w521336 : w863326 (map φ G) (φ ∘ x) w062847 (ρ.map φ) := ((w134777 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨w609319, ρ', w347941, w694965⟩ := ((w134777 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) w062847 (ρ.map φ) w521336).2.2.1 μ' Φ hΦ
  obtain ⟨D, w675665, -, w378662⟩ := w351362 w134777 w003732 w105413 hpos
  have hDF : D.ring = v110816 X₀ := by
    have w382133 : D.map (RingHom.id F) = D := by
      cases D
      simp only [w569116.map, w909474]
    simpa only [w382133, w909474] using w378662 F (RingHom.id F)
  have w992781 : v110816 w062847 = v110816 (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = v110816 w062847 := by rw [w992781, w378662 E φ]
  have hmem : ∀ f ∈ v110816 X, f.map φ ∈ v110816 w062847 := by
    intro f hf
    rw [← hDE]
    exact ((cells.w930249.w814691 F (w236986 δ) D w675665).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← w651051])
  have w477261 : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ v110816 (Φ ∘ w062847) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [w466334 f, ← w609319]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact w806388 _ a h
  have hk : ∀ k ∈ Set.Icc (2 * w236986 δ) (4 * w236986 δ), ∃ y ∈ v110816 (Φ ∘ w062847), w371391 k y ∧
      v804745 {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, w573381⟩ := hι.2.2 k hk
    exact ⟨y, w477261 y hy, w251377 ho hl, w573381⟩
  obtain ⟨y, hyr, w895458, hyv⟩ := hk (2 * w236986 δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, w172296, w525928⟩ := hk (2 * w236986 δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', w411446, -, w878197⟩ := (cells.w793905 E (w236986 δ) (D.map φ)
    μ' (((cells.w930249.w814691 F (w236986 δ) D w675665).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have w245145 : C'.ring = v110816 (Φ ∘ w062847) := by rw [← w878197.2, hDE, w609319]
  have w543177 := w759540 w134777 hpos φ
  obtain ⟨c, hc0, hc⟩ := (w105413 δ E _ _ w543177).2
  have w562137 : ∀ j, Φ c * (Φ ∘ w062847) j ∈ v110816 (Φ ∘ w062847) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← w992781] at h₁
    rw [Function.comp_apply, ← map_mul, ← w609319]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have w065503 : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have w112814 : ∑ i, φ (l i) • (Φ ∘ w062847) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • w062847 i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ w062847) i = Φ (∑ i, φ (l i) • w062847 i) := by
      simp only [Function.comp_apply, map_sum, w825002]
    rw [h₂, h₁]
    intro h
    apply w764872
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', w781208, hH, w837062, w713276, heq⟩ := w795648 cells hg w347941 C'
    w411446 w245145 (fun i => φ (l i)) w065503 w112814 (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) w562137 y z hyr hzr w895458 w172296
  refine ⟨Φ ∘ w062847, ρ', c', y, z, n, H, H', w347941, ?_, w895458, w172296, hyv, w525928, hc', w781208, hH, w837062, w713276, heq⟩
  rw [w694965, hμ']
  rfl

end w439130.w705092.w151119
