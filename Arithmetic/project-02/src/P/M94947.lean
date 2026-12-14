module

public import P.M36795

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w080701.w894829
open w903466 v767560

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X}

theorem w336074 (h : w848504 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, w530770 z u ≤ w530770 z' u) :
    w225675 (proj 𝒦 z) ≤ w225675 (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := w304560 h hc z
  have h₁ := (w304560 h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (w248048 (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [w603083 (proj 𝒦 z')]

theorem w340780 (h : w848504 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, w530770 z v ≤ w530770 u v)
    (e' : w225675 u ^ 2 ≤ w530770 z u) : proj 𝒦 z = u := by
  have short := w336074 h hc e
  rw [w999090 (h.w014900 hc) hu] at short
  have w305471 := (w304560 h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (w603083 _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem w172433 (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    w225675 z ^ 2 = w225675 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [v758105, (w304560 h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction w328301 X] [MetricSpace X] [w903466 X] [v767560 X] [IsIsometricSMul w328301 X]
  [SMulCommClass w328301 ℝ≥0 X] {Δ : Type}

def w790105 (Z : w131897 → Δ) (J : Finset v642603) : Subgroup w328301 :=
  w006465 (Setoid.ker Z) ⊓ (w250782 J).subgroupOf (w354531 v642603)

theorem w529076 {Z : w131897 → Δ} {J : Finset v642603} {g : w328301} : g ∈ w790105 Z J ↔ w205776 g Z = Z ∧ Renaming g.1 J :=
  and_congr w361524.symm Iff.rfl

theorem w107745 (Z : w131897 → Δ) (J : Finset v642603) : Finite (w790105 Z J) :=
  haveI := w843063 J
  Finite.of_injective (fun g : w790105 Z J => (⟨g.1.1, g.2.2⟩ : w250782 J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : w250782 J => s.1) e))

theorem w485007 {I I₀ : Finset v642603} (hd : Disjoint I I₀) {Z : w131897 → Δ} (w512847 : DependsOn Z (I : Set v642603))
    {y : X} (hy : w964890 I y) {A : Set X} (hA : w248633 A)
    (h : ∀ (g : w328301) (J : Finset v642603), w205776 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    w831599 Z y ∈ A := by
  let F : Finset v642603 → Set X := fun J => {v | ∀ g ∈ w790105 Z (J \ I₀), g • v = v}
  have cc : ∀ J, w248633 (F J) := fun J => (w822078 _).1.w014900 (w822078 _).2
  have anti : Antitone F := fun J J' w513829 v w573381 g hg =>
    w573381 g (w529076.2 ((w529076.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff w513829 le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : w328301) (J : Finset v642603), w205776 g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun w573381 g J hg r w513829 => Set.mem_iInter.1 w573381 J g (w529076.2 ⟨hg, ?_⟩),
      fun w573381 => Set.mem_iInter.2 fun J g hg =>
        w573381 g _ (w529076.1 hg).1 (w529076.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint w513829]
  have lim := w019087 cc anti ⟨0, Set.mem_iInter.2 fun J g _ => w834850 g⟩ y
  rw [inter, w699592 hd w512847 hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := w107745 Z (J \ I₀)
  let _ := Fintype.ofFinite (w790105 Z (J \ I₀))
  have : IsIsometricSMul (w790105 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (w790105 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun w573381 g => w573381 g.1 g.2, fun w573381 g hg => w573381 ⟨g, hg⟩⟩
  rw [fixed, ← w304316]
  refine w273300 _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (w529076.1 g.2).1 (w529076.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset v642603}

theorem w150844 {x y y' : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w117804 W I y)
    (hy' : w117804 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (w036615.v114596 I).g⁻¹ • v = v := fun v => by rw [w036615.v114596, inv_one, one_smul]
  exact (w890365 (B := w036615.v114596 I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem w449085 {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w117804 W I y) (u : W.M.F) :
    w248633 {w | w117804 W I w ∧ w530770 (x ⊞₂ y) u ≤ w530770 (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := w720760 (W := W) I
  have cont : Continuous fun w : W.M.F => w530770 (x ⊞₂ w) u :=
    w491093.comp ((w327532.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.w014900 closed).convex w hw.1 w' hw'.1 t ht
  have w281695 : x ⊞₂ w281695 w w' t = w281695 (x ⊞₂ w) (x ⊞₂ w') t := by
    refine w626702 ht ?_ ?_
    · rw [w150844 hN hx hw.1 mem, w150844 hN hx hw.1 hw'.1, w525881 w w' ht]
    · rw [w150844 hN hx mem hw'.1, w150844 hN hx hw.1 hw'.1, w038080 w w' ht]
  have w075877 := w135531 u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [w281695, w044525 _ u, w044525 _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [w044525 _ u, w044525 _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem w968396 (hd : Disjoint I I') {Z' : w131897 → Δ} (hZ' : DependsOn Z' (I' : Set v642603)) {x y u : W.M.F}
    (hN : w521195 x) (hx : w964890 I x) (hy : w964890 I' y)
    (hu : ∀ (g : w328301) (J : Finset v642603), w205776 g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    w530770 (x ⊞₂ y) u ≤ w530770 (x ⊞₂ w831599 Z' y) u := by
  refine (w485007 hd.symm hZ' hy (w449085 hN hx (hy.v187697 hd) u) fun g J hg r w513829 => ?_).2
  refine ⟨(hy.v187697 hd).g r w513829.symm, le_of_eq ?_⟩
  rw [← w446982 g, w497732, hx g J r w513829.symm, hu g J hg r w513829]

theorem w766637 (hd : Disjoint I I') {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w964890 I' y) :
    w497544 I (x ⊞₂ y) = x ⊞₂ w962033 y := by
  obtain ⟨cone, closed⟩ := w070183 (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := w304560 w070370.1 w070370.2 y
  have w775305 : w530770 x (w962033 y) = 0 := hN.w520991 ⟨I, hx⟩ inv
  refine w340780 cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v w573381 => ?_) ?_
  · rw [← w487753 ()]
    exact w968396 hd (fun _ _ _ => rfl) hN hx hy fun g J _ r w513829 => w573381 g J r w513829.symm
  · have h₁ := w828581 (x ⊞₂ y) x (w962033 y)
    have h₂ := w828581 x x y
    have h₃ := w828581 (w962033 y) x y
    rw [w206583, w450247 hd hN hx hy, w044525] at h₂
    rw [w044525 _ x, w775305, w044525 _ y, w044525 (w962033 y)] at h₃
    rw [w909958, w775305]
    change w530770 y (w962033 y) = w225675 (w962033 y) ^ 2 at sq
    linarith

end w357961.w080701.w894829
