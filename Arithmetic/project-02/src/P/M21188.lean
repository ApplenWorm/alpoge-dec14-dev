import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w263109

theorem w873980 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [w289150.v129527, w289150.Over, S.w460929, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem w343957 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    w687699 κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [w687699, Pi.single_apply, Algebra.smul_def]

theorem w070337 {F : Type} [Field F] {ρ : ℕ} (w929335 x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (w929335 * (x / g * l j)) = w929335 * x * (q / g) + w929335 * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (w929335 * (x / g * l j)) = w929335 * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem w302550 {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = v231836 a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [v231836, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem w145730 {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • v231836 a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [v231836, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end w263109

open w263109 in
theorem w667292 : w987383 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := w265582.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with w357142
  obtain ⟨w396367, hdt, hdc, hlift⟩ := hE.lift
  have w224024 : w396367 τ = 1 := by simp [w357142, hdt, hdc]
  have w551961 : τ ≠ 0 := fun h => by simp [h] at w224024
  have w159317 : algebraMap Ω F τ ≠ 0 := by simpa using w551961
  have w288061 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, w224024, map_one]
  have w512329 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have w357647 : G β ≠ 0 := hG.w083519.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have w240261 : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at w240261; exact w357647 w240261
  have hu : G β / i'.s ∈ V := (v759039 V hs0).1 w240261.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • v231836 E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • v231836 E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • v231836 E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • v231836 E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, w253056⟩ := hd.base
    have := hdl _ ⟨j, hj, w253056⟩ z hz
    convert this using 1
    simp only [v231836, w288061, w512329, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.w224517 β) → ∀ a ∈ M.v129527 β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [w873980] at ha)
  have w247319 : ∀ β', (β' = β ∨ β' = S.w224517 β) → w687699 E.κ (G β • w991681 E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : w351761 M P β' ∈ V := by
      unfold w351761; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with w218842
    set q := E.a p / E.X.D p with w072005
    set gen := M.gen E.X β' with w566505
    set A : F := ∑ j, E.κ j • lam β' j with w948971
    have hw0 := hO _ (hc.lift β')
    set w579066 := τ • (A - q) / gen with w747560
    have hsplit : w687699 E.κ (G β • w991681 E.X M P lam β') =
        (G β * w351761 M P β') • (q / gen, 1 / gen) + (G β * (w351761 M P β' * w579066 / algebraMap Ω F τ), 0) := by
      simp only [w687699, w991681, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [w747560, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, w948971]
        exact w070337 _ _ _ _ _ _ _ w159317
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.v259673
    · have hgen : gen = p / E.X.D p := by simp [w566505, w289150.gen, hn, w218842]
      rcases w302550 E.a E.X.D p q w072005 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, w253056⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, w253056⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, w720060, w217055, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ w720060)
      have w018247 : j.φ ≠ 0 := fun h => w217055 (by simp [h])
      rw [w145730 E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) w159317 w018247 w217055
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ w720060) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {w991681 E.X M P lam β, w991681 E.X M P lam (S.w224517 β)}), w687699 E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [w343957]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact w247319 β (.inl rfl)
      · exact w247319 _ (.inr rfl)
  have hmem : i.g ∈ w502884 (w648733 d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {w991681 E.X M P lam β, w991681 E.X M P lam (S.w224517 β)})), w687699 E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : w687699 E.κ (0 : w467740 F ρ) = 0 := by ext <;> simp [w687699]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← w584171, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : w687699 E.κ (a • x) = a • w687699 E.κ x := by
      change w731036 E.κ ((a : F) • x) = (a : F) • w731036 E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end w439130.w893729.v024315
