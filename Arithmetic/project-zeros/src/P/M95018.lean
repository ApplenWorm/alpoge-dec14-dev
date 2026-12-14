module
public import P.M51528

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w357961.w080701 w883580.Field w920300.w196431.v556251

section Closed

variable {T : v556251} {Λ : T.Sub Unit} (h : v696127 T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.w696799 Γ')
  (f : Γ →* Γ')

private theorem w282422 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.v663963 (w996693 ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.v663963 (w996693 ℤ fun _ : Unit => i) := by
      rw [v747052.Sub.v795506]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.w088030 g (w996693 ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [v747052.Sub.v795506 Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem w099050 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (w282422 a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.v392018 g h₀
  have hle := w282422 a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.v886177 g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.v171196 g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem w887529 {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.w455080 Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.w455080 ι (w112326 h ι)
  exact w099050 a g hΛ hg ι hP hP

def w450137 (hf : ∀ g, a.app (f g) Λ = Λ) : (T.w340776 Λ h).w696799 Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => w887529 h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  w088030 g := a.w088030 (f g)
  w530411 g := a.w530411 (f g)
  w857491 g := a.w857491 (f g)

private theorem w163900 (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : v696127 T Λ₀) : v696127 T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.w455080 Unit hL
  have ho : T.o.pow Unit = T.o := w357961.v556251.w972527 T.o
  have hφ : T.w857491 φ (T.o.pow Unit) ∈ T.C Unit := T.w647272 φ _ w357961.v556251.w909028
  have hφ' : T.w857491 (-φ) (T.o.pow Unit) ∈ T.C Unit := T.w647272 (-φ) _ w357961.v556251.w909028
  refine ⟨a.w863430 g hL, φ, ?_, ?_⟩
  · have e := (a.v171196 g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.w103770, ho] at e
    exact e
  · have e := (a.v171196 g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.w103770, ho] at e
    exact e

private theorem w022403 (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : v696127 T (a.app g Λ₀)) :
    v696127 T Λ₀ := by
  have e := w163900 a g⁻¹ h₀
  rwa [a.v392018 g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.w696799 Γ)
  (w243174 : w322504.w696799 Γ M)

private theorem w042464 (g : Γ) (z : M.F) : (w243174.w392085 g z).w219048 = w243174.w392085 g z.w219048 := by
  have hm : (w243174.w392085 g z).v463997 = z.v463997 := by
    unfold w560912.v463997
    rw [show (w243174.w392085 g z).v008408 = z.v008408 from w322504.w186187 (w243174.hom g) (w243174.w553964 g Unit) z]
  unfold w560912.w219048
  rw [hm]
  apply w560912.w014939 dense_univ
  intro c _
  simp [w560912.w328518, w322504.w696799.w120855]

private theorem w307753 (w640775 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.w199037 S) = B.w199037 ((w243174.hom g).app κ S))
    (g : Γ) {n : B.T.tow738040.X} (hn : v696127 B.T n.pt.1) (hn' : v696127 B.T (a.w640331 g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    v159054 hn' ((B.w340776 (a.w640331 g n).pt.1 hn').v485645.w893878 (w243174.w392085 g y)) =
      a.w640331 g (v159054 hn ((B.w340776 n.pt.1 hn).v485645.w893878 y)) := by
  set v₁ := (B.w340776 n.pt.1 hn).v485645 with hv₁
  set v₂ := (B.w340776 (a.w640331 g n).pt.1 hn').v485645 with hv₂
  have hfy : (Set.range (w243174.w392085 g y).step).Finite := by
    have e : (w243174.w392085 g y).step = (w243174.hom g).app Unit ∘ y.step := funext fun c => w243174.w120855 g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.w255624 y hy
  have l₂ := v₂.w255624 (w243174.w392085 g y) hfy
  have hmem : ∀ β : ℝ, B.T.w857491 (-β) (w747904 hn (B.w199037 (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.w647272 (-β) _ (v₁.pure (y.step β)).1
  have w181343 : ∀ β : ℝ, B.T.w857491 (-β) (w747904 hn' (B.w199037 ((w243174.hom g).app Unit (y.step β)))) =
      a.app g (B.T.w857491 (-β) (w747904 hn (B.w199037 (y.step β)))) := by
    intro β
    have hX := (B.w087250 (y.step β)).1
    have hX' := (B.w087250 ((w243174.hom g).app Unit (y.step β))).1
    set E := max (w236842 hn) (w236842 hn')
    rw [← w856953 hn hX (le_max_left _ _), ← w856953 hn' hX' (le_max_right _ _), ← w640775,
      w357961.v556251.w972527, w357961.v556251.w972527]
    have hXC : B.w199037 (y.step β) ∈ B.T.C Unit := hX.1
    have w355375 : B.T.w857491 (-E) (B.w199037 (y.step β)) ∈ B.T.C Unit := B.T.w647272 (-E) _ hXC
    have w929843 : n.pt.1 ∈ B.T.C Unit := B.T.w455080 Unit n.pt.2
    rw [a.w857491 g (-β) _ ((B.T.C Unit).inf_mem w929843 w355375), a.v467638 g w929843 w355375, a.w857491 g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.w893878 y).pt.1 ∈ B.T.C Unit := B.T.w455080 Unit (v₁.w893878 y).pt.2
  have hℓ₂ : (v₂.w893878 (w243174.w392085 g y)).pt.1 ∈ B.T.C Unit := B.T.w455080 Unit (v₂.w893878 (w243174.w392085 g y)).pt.2
  apply v887503.ext
  apply Subtype.ext
  change (v159054 hn' (v₂.w893878 (w243174.w392085 g y))).pt.1 = a.app g (v159054 hn (v₁.w893878 y)).pt.1
  have e₁ : (v159054 hn' (v₂.w893878 (w243174.w392085 g y))).pt.1 = (v₂.w893878 (w243174.w392085 g y)).pt.1 := w289516 hn' _
  have e₂ : (v159054 hn (v₁.w893878 y)).pt.1 = (v₁.w893878 y).pt.1 := w289516 hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.w857491 (-β) (w747904 hn' (B.w199037 ((w243174.w392085 g y).step β))) ≤ _
    rw [w322504.w696799.w120855, w181343 β]
    exact (a.v171196 g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have w974735 : (v₁.w893878 y).pt.1 ≤ a.app g⁻¹ (v₂.w893878 (w243174.w392085 g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.w857491 (-β) (w747904 hn (B.w199037 (y.step β))) ≤ _
      rw [← a.v392018 g (hmem β)]
      apply (a.v171196 g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← w181343 β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.w857491 (-β) (w747904 hn' (B.w199037 ((w243174.w392085 g y).step β))) ≤ _ at hβ
      rwa [w322504.w696799.w120855] at hβ
    have e := (a.v171196 g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr w974735
    rwa [a.v886177 g hℓ₂] at e

theorem w750911 (w640775 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.w199037 S) = B.w199037 ((w243174.hom g).app κ S))
    (g : Γ) (n : B.T.tow738040.X) (z : M.F) : a.w640331 g (w617739 B n z) = w617739 B (a.w640331 g n) (w243174.w392085 g z) := by
  by_cases hn : v696127 B.T n.pt.1
  · have hn' : v696127 B.T (a.w640331 g n).pt.1 := w163900 a g hn
    rw [w076727 hn, w076727 hn']
    have w107372 : Isometry (w243174.w392085 g) := w322504.w483992 (w243174.hom g) (w243174.w553964 g Unit)
    have w264725 : (fun y => v159054 hn' ((B.w340776 (a.w640331 g n).pt.1 hn').v485645.w893878 (w243174.w392085 g y))) =
        fun y => a.w640331 g (v159054 hn ((B.w340776 n.pt.1 hn).v485645.w893878 y)) :=
      Continuous.ext_on w560912.w905942
        ((v159054 hn').continuous.comp ((B.w340776 (a.w640331 g n).pt.1 hn').v485645.w197083.comp w107372.continuous))
        ((a.w733720 g).continuous.comp ((v159054 hn).continuous.comp (B.w340776 n.pt.1 hn).v485645.w197083))
        (fun y hy => w307753 B a w243174 w640775 g hn hn' y hy)
    unfold w877358.v885041
    rw [w042464 w243174 g z]
    exact (congrFun w264725 z.w219048).symm
  · have hn' : ¬ v696127 B.T (a.w640331 g n).pt.1 := fun h' =>
      hn (w022403 a g (B.T.w455080 Unit n.pt.2) h')
    unfold w617739
    rw [dif_neg hn, dif_neg hn']

end Block

end w920300.w196431
