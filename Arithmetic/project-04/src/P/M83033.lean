import P.M17190

noncomputable section

open Filter

namespace w439130.w705092.v262492

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w266343 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ}
    (hB : U.w026923 B) (m : ℕ) : U.w026923 ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, w081924, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using w081924 _ _ ih hB

private lemma w948455 (hM : w110100) {U : w166840 X n} (hU : U.w169128)
    {φ χ : X → ℝ} (hφ : U.v414791 φ) (hχ : U.v414791 χ) (m : ℕ) : U.v414791 (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have w081924 := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', w081924 _ _ hB (w266343 hM hU hC m),
    w081924 _ _ hB' (w266343 hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma w693908 {U : w166840 X n} {φ : X → ℝ} (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w015958 (hC : w857110) {U V : w166840 X n} {J : X → ℂ} (hU : U.w712291)
    (hV : U.w575226 V J) {φ : X → ℝ} (h : U.v414791 φ) : V.v414791 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, w559697, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', w559697 B hB, w559697 B' hB', rfl⟩

private lemma w404796 (hH : w696459) {W : w166840 X (n + 1)} (hW : W.w169128) {φ ψ : X → ℝ}
    (hφ : W.w021741 φ) (hψ : W.w021741 ψ)
    (w450980 : ∃ᶠ l in v094498 n, (W.v532100 l).v838020 ψ ≤ 2 * (W.v532100 l).v838020 φ) :
    0 ≤ W.w789529 (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨w947525, -⟩ := hH n X W hW
  have hφ' := w947525 φ hφ
  have hψ' := w947525 ψ hψ
  obtain ⟨l, hl, hlφ, w169184⟩ := (w450980.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.w021741 ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, w169184] at hl
  linarith

theorem w278178 : w750806 := by
  intro w080602 w821127 w241891 w733063 w020122 w462521 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, w629838⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • v034202 y + U.α := ⟨_, rfl⟩
  obtain ⟨w465502, -, -, w773226, hcover, -⟩ := w462521 (n + 1) d X U y hU.1 hy
  have w248438 : U.w026923 U.α := (w080602.w998366 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have w788170 : U.w021741 L := w693908 hL
  have hΛ : U.w021741 Λ := by
    rw [w629838]
    exact Submodule.add_mem _ (Submodule.sub_mem _ w788170 (Submodule.smul_mem _ _ (Submodule.subset_span w465502)))
      (Submodule.subset_span w248438)
  obtain ⟨r, ξ, w271623, w286080, w649936, hσ⟩ := w733063 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, w534393, hχ, w855606, hdim⟩ := w020122 n r X U ξ hU w271623 w286080
  have hV : V.w712291 := (w080602.change (n + 1) X U V 1 hU hUV).1
  have w986335 : V.v414791 (L + (μ : ℝ) • χ) :=
    w948455 w080602.w998366 hV.1 (w015958 w080602.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).v832321 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.w919787 y := w773226 V 1 hUV
    obtain ⟨w251723, -, -, -, w096861, -⟩ := w462521 (n + 1) d X V y hV.1 hyV
    have hβ : V.w021741 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • v034202 y) :=
      Submodule.sub_mem _ (w693908 w986335) (Submodule.smul_mem _ _ (Submodule.subset_span w251723))
    have w192123 : ∀ V' J, V.w575226 V' J → 0 ≤ V'.w789529 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • v034202 y) := by
      intro V' J w260862
      obtain ⟨hV', -, -, w552055⟩ := w080602.change (n + 1) X V V' J hV w260862
      have w782347 : V'.w919787 y := (w462521 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J w260862
      have w251948 : V'.w026923 (v034202 y) := (w462521 (n + 1) d X V' y hV'.1 w782347).1
      have w398924 : V'.v414791 (L + (μ : ℝ) • χ) := w015958 w080602.change hV w260862 w986335
      refine w404796 w821127 hV'.1 (w693908 w398924) (Submodule.subset_span w251948) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' w782347 w398924 hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨w200667, w729913⟩ := w096861 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((w080602.w998366 (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (w693908 w986335)).1.comp
          w200667.continuousOn fun _ hz => hz
      rw [((w552055 _ ((E j).proj y) (E j).deg w729913).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, w767044⟩ := w241891 n X V _ hV hβ (Or.inr w192123) 1 one_pos
    have w536571 : V.α = U.α := by
      funext x
      simp only [w166840.α, w534393]
    have w990265 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • v034202 y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [w536571, w629838]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [w990265] at hh
    obtain ⟨g, hg, hgf, w247319⟩ := w855606 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg w247319
    apply w767044
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 w788170
    have hd' : (dim ((U.pull ((E j).proj y)).v832321 (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).v832321 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.v957260 * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.w907786 (Λ + (μ : ℝ) • U.α) = U.w907786 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • U.α) := by
      rw [w629838, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at w649936
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.v957260 * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.w907786 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.v957260 * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.v957260 * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.w907786 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left w649936 h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end w439130.w705092.v262492
