module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642
public import P.M12605
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w611696 {Γ Δ : Type} {W₀ : w131897 → Γ} {Z : w131897 → Δ} {I₀ J₀ : Finset v642603}
    (w694585 : DependsOn W₀ (I₀ : Set v642603)) (w781847 : DependsOn Z (J₀ : Set v642603)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : w748083 y) (hf : w748083 f) (hS : w748083 S) :
    ∃ (g g' : w328301) (I J : Finset v642603), Disjoint I J ∧ w205776 g W₀ = W₀ ∧ w205776 g' Z = Z ∧
      w964890 I (g • y) ∧ w964890 I (g • f) ∧ w964890 J (g' • S) := by
  classical
  obtain ⟨w589179, w169777⟩ := hy
  obtain ⟨w871030, hKf⟩ := hf
  obtain ⟨w305071, w825365⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := w070184 ((w589179 ∪ w871030) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := w070184 (w305071 \ J₀) (J₀ ∪ ((w589179 ∪ w871030) ∩ I₀ ∪ I₁))
  have hK : (w589179 ∪ w871030) ∩ I₀ ∪ (w589179 ∪ w871030) \ I₀ = w589179 ∪ w871030 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have w555793 : w305071 ∩ J₀ ∪ w305071 \ J₀ = w305071 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((w589179 ∪ w871030) ∩ I₀) ((w589179 ∪ w871030) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (w305071 ∩ J₀) (w305071 \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (w589179 ∪ w871030) ∩ I₀ ∪ I₁, w305071 ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine w080701.Renaming.w238273 hg.renaming.1 ?_ w694585
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine w080701.Renaming.w238273 hg'.renaming.1 ?_ w781847
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (w169777.mono (by rw [hK]; exact Finset.subset_union_left)).w800454 hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).w800454 hg hd
  · exact (w825365.mono w555793.symm.le).w800454 hg' hd'

theorem w843088 {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : w328301) : h.IsRat (g • y) R B := by
  rw [w058570.v050755]
  exact hy.v481252 g

theorem w895644 (ν : h.v001272) (t : v921748 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.v485645 p).v885041 (t p))
    (g : w328301) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.w152852 y) :
    h.w664959 ν (g • y) = h.w664959 ν y := by
  have hs : ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.w167406 p).w640331 g ((h.v485645 p).v885041 (t p)) = (h.v485645 p).v885041 (t p) := by
      rw [← v166225.w275783, ← w058570.v050755, hg p hp]
    have hb : (h.v485645 p).b (g • y) (ν.n p) = (h.v485645 p).b y (ν.n p) := by
      rw [ht p hp, w058570.v050755]
      conv_lhs => rw [← key]
      exact v166225.w115964 h p g y _
    rw [hb]
  have hh : h.v319926 (g • y) = h.v319926 y := by
    rw [w058570.v050755]
    exact h.toExt.w828727 g hy
  unfold v166225.w664959
  rw [hh, hs]

end w883580.Field.v690086.w456370
