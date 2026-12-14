import P.M66415

noncomputable section

open Filter

namespace w439130.w705092.Core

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

private lemma w448198 (hC : w857110) {U V : w166840 X n} {J : X → ℂ} (hU : U.w712291)
    (hV : U.w575226 V J) {φ : X → ℝ} (h : U.w021741 φ) : V.w021741 φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma w376503 {U V : w166840 X n} {J : X → ℂ} (hV : U.w575226 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, w976298, -⟩, -⟩ := hV
  rw [w976298]
  exact fun x hx => hx.1

private lemma w356293 (hM : w110100) {U V : w166840 X n} {J : X → ℂ} (hU : U.w169128)
    (hV : U.w575226 V J) (l : Fin n) : V.w418478 fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma w404796 (hH : v262492.w696459) {W : w166840 X (n + 1)} (hW : W.w169128) {φ ψ : X → ℝ}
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
  intro w080602 hE w397415 w733063 w020122 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht w701769 η hη
  obtain ⟨Λ, w629838⟩ : ∃ Λ : A.v752461 i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have w248438 : W.w026923 W.α := (w080602.w998366 (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have w788170 : W.w021741 L := w693908 hL
  have hΛ : W.w021741 Λ := by
    rw [w629838]
    exact Submodule.add_mem _ (Submodule.sub_mem _ w788170 (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span w248438))
  obtain ⟨r, x, w754227, hxW, w649936, hσ⟩ := w733063 n c μ t _ W Λ hW hΛ hμ ht w701769
  obtain ⟨V, χ, hWV, w534393, hχ, w855606, hdim⟩ := w020122 n r _ W x hW w754227 hxW
  have hV : V.w712291 := (w080602.change (n + 1) _ W V 1 hW hWV).1
  have w986335 : V.v414791 (L + (μ : ℝ) • χ) :=
    w948455 w080602.w998366 hV.1 (w015958 w080602.change hW hWV hL) hχ μ
  have w090457 : ∀ j (h : i ≤ j), W.v372544 (A.v791119 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((w397415 X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.v791119 h)).v832321 ((L + (μ : ℝ) • χ) ∘ A.v791119 h)) : ℝ)
  · exfalso
    have w251723 : V.w021741 (ψ ∘ A.proj i) := w448198 w080602.change hW hWV hψ
    have hβ : V.w021741 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (w693908 w986335) (Submodule.smul_mem _ _ w251723)
    have w219502 : 0 < (A.N i).index := (w397415 X A i).1
    have w192123 : ∀ V' J, V.w575226 V' J → 0 ≤ V'.w789529 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J w260862
      obtain ⟨hV', -, -, w552055⟩ := w080602.change (n + 1) _ V V' J hV w260862
      have w398924 : V'.v414791 (L + (μ : ℝ) • χ) := w015958 w080602.change hV w260862 w986335
      have w251948 : V'.w021741 (ψ ∘ A.proj i) := w448198 w080602.change hV w260862 w251723
      refine w404796 hE.w772576 hV'.1 (w693908 w398924) w251948 ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (w376503 hWV (w376503 w260862 hy))
      have w245098 : ∀ l, V'.w418478 fun y => U.p (A.proj i y) l := by
        intro l
        have h := w356293 w080602.w998366 hV.1 w260862 l
        simpa [w534393, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps w245098 w398924 (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have w941849 : V.v372544 (A.v791119 h) ((A.N j).relIndex (A.N i)) :=
        ((w080602.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.v791119 h) _ (w090457 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.v791119 h) (A.v791119 h ⁻¹' V.Ω) :=
        ((w080602.w998366 (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (w693908 w986335)).1.comp
          ((w397415 X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((w552055 _ (A.v791119 h) _ w941849).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr w192123) (1 / t) (by positivity)
    have w536571 : V.α = W.α := by
      funext y
      simp only [w166840.α, w534393]
    have w990265 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [w536571, w629838]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [w990265] at hg
    obtain ⟨g', hg', hgg', w307406⟩ := w855606 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have w568271 : g' = 0 := hσ k hk g' hg' w307406
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, w568271]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.v791119 h)).v832321 ((L + (μ : ℝ) • χ) ∘ A.v791119 h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.v752461 j) (A.v791119 h) ((A.N j).relIndex (A.N i)) μ L (w090457 j h) w788170
    have hd' : (dim ((W.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h)) : ℝ) ≤
        dim ((V.pull (A.v791119 h)).v832321 ((L + (μ : ℝ) • χ) ∘ A.v791119 h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.w907786 (Λ + (c / t : ℝ) • W.α) =
        W.w907786 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [w629838]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at w649936
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.w907786 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.w907786 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end w439130.w705092.Core
