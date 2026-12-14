import P.M03566
noncomputable section
namespace w439130.w618655.w364211
open w902588 Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K]

theorem w698352 (L : w325526) (X : Frame ℂ K) (P : w877358 ℂ K) {u : K} (hu : P.v121985 u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.w348956 ℂ K u (w063401 L P hu)
  have e := L.w302471 ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem w104933 (L : w325526) (X : Frame ℂ K) (P : w877358 ℂ K) {u t : K} (hu : P.v121985 u = 1)
    (ht : P.v121985 t = 1) (w : ℕ) (φ : K) : P.v494659 0 (φ / X.D u ^ w) ↔ P.v494659 0 (φ / X.D t ^ w) := by
  by_cases w425015 : φ = 0
  · simp [w425015, w877358.v494659]
  · have du := pow_ne_zero w (w698352 L X P hu)
    have dt := pow_ne_zero w (w698352 L X P ht)
    have e : P.v121985 (X.D u) = P.v121985 (X.D t) := by
      have := L.w381394 ℂ K X P u hu
      have := L.w381394 ℂ K X P t ht
      omega
    rw [v364476 P (div_ne_zero w425015 du), v364476 P (div_ne_zero w425015 dt), w620740 L P w425015 du,
      w620740 L P w425015 dt, v182947 L P (w698352 L X P hu), v182947 L P (w698352 L X P ht), e]

theorem w136555 (L : w325526) (fd : w050295) : ∃ X : Frame ℂ K, w668302 ℂ X.x ≤ 2 * w236986 ℂ K + 1 := by
  have := L.w807625 ℂ K
  obtain ⟨P⟩ : Nonempty (w877358 ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.w348956 ℂ K t (w063401 L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem w406735 (L : w325526) (fd : w050295) (X : Frame ℂ K) {g : ℕ} (hg : w236986 ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.w581873 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem w141246 (L : w325526) (fd : w050295) (g : ℕ) : w236986 ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := w136555 L fd (K := K)
    exact ⟨X, w406735 L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem w631358 {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303} {φ : ∀ π x, (C π x).K}

theorem w039663 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : w628217 Γ C)
    (hX : w490344 Γ C fun π x => (X π x).x) (w731930 : w733139 w) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine w023249 dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.w194671 (fun π => 2 * g (ρ.par π) + 1) hc' ((w984803 tg).comp ρ.w050328) ?_ fun Γ'' ρ' u hu =>
    dl.and (w803096 L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (w511568 L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.w107538 (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((w731930.comp ρ.w050328).comp ρ'.w050328))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : w236986 ℂ (ρ.v539520 C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (w104933 L _ _ hu ht _ _).1 h⟩

theorem w217134 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : w628217 Γ C) (hX : w490344 Γ C fun π x => (X π x).x) (w731930 : w733139 w) (w513829 : w133511 J)
    (hφ : w765830 Γ C J φ') :
    v282432 Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, w282805, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => w631358 (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.w342952 w513829 fun Γ' ρ j =>
    w039663 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (w731930.comp ρ.w050328) (hφ.v601682 ρ j)) ?_
  refine kl.w846684 (fun π => w π * (2 * g π + 2 * ex π)) hc
    (w731930.mul (((w733139.const 2).mul tg).add ((w733139.const 2).mul w282805))) ?_ fun Γ' ρ f hf =>
      dl.imp (w039663 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (w731930.comp ρ.w050328) hf)
        (kl.span (hc.pull ρ) (w513829.comp ρ.w050328) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : w668302 ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem w460867 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098)
    {g : Γ.P → ℕ} (hc : w628217 Γ C) (w761321 : w733139 g) : v282432 Γ fun π x => w236986 ℂ (C π x).K = g π := by
  obtain ⟨gb, w079780, hgb⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => w141246 L fd (g π)
  refine kl.w719448 (fun π => 2 * gb π + 1) hc (w984803 w079780) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (w141246 L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := w136555 L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), w406735 L fd X' hgen⟩
  · obtain ⟨ex, w282805, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((w733139.const 2).mul w079780).comp ρ.w050328).add ((w733139.const 2).mul w282805)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (w133511.fin ((w761321.comp ρ.w050328).comp ρ'.w050328)) hφ)
          (w217134 L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (w133511.fin ((w761321.comp ρ.w050328).comp ρ'.w050328)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : w236986 ℂ (ρ.v539520 C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : w668302 ℂ (X π x).x ≤ ex π := hex π x
    omega

end w439130.w618655.w364211
