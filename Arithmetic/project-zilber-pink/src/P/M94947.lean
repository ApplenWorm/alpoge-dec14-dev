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
  obtain ⟨hp, h₁, -⟩ := w304560 h hc z
  obtain ⟨-, -, h₂', -⟩ := w304560 h hc z'
  nlinarith [e _ hp, h₂' _ hp, w603083 (proj 𝒦 z'),
    (le_abs_self _).trans (w248048 (proj 𝒦 z') (proj 𝒦 z))]

theorem w340780 (h : w848504 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, w530770 z v ≤ w530770 u v) (e' : w225675 u ^ 2 ≤ w530770 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := w304560 h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [v758105]; linarith [e _ hp, h₂ u hu, w044525 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem w172433 (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    w225675 z ^ 2 = w225675 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [v758105]; linarith [(w304560 h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction w328301 X] [MetricSpace X] [w903466 X] [v767560 X] [IsIsometricSMul w328301 X]
  [SMulCommClass w328301 ℝ≥0 X] {Δ : Type}

def w790105 (Z : w131897 → Δ) (J : Finset v642603) : Subgroup w328301 :=
  w006465 (Setoid.ker Z) ⊓ (w250782 J).subgroupOf (w354531 v642603)

theorem w529076 {Z : w131897 → Δ} {J : Finset v642603} {g : w328301} :
    g ∈ w790105 Z J ↔ w205776 g Z = Z ∧ Renaming g.1 J := by
  rw [w790105, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← w361524]; rfl

theorem w107745 (Z : w131897 → Δ) (J : Finset v642603) : Finite (w790105 Z J) := by
  have := w843063 J
  exact Finite.of_injective (fun g : w790105 Z J => (⟨g.1.1, (w529076.1 g.2).2⟩ : w250782 J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def w604761 (Z : w131897 → Δ) (I₀ : Finset v642603) : Subgroup w328301 where
  carrier := {g | ∃ J : Finset v642603, w205776 g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, w455624, w564648, hgd⟩ ⟨J', w945647, w366418, w061861⟩ =>
    ⟨J ∪ J', show w205776 g (w205776 h Z) = Z by rw [w945647, w455624],
      (w564648.mono Finset.subset_union_left).mul (w366418.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, w061861⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.v122109 ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, w455624, w564648, hgd⟩ => ⟨J,
    (congrArg (w205776 g⁻¹) w455624).symm.trans (congrArg (w205776 · Z) (inv_mul_cancel g)), w564648.v308409, hgd⟩

private theorem w006293 (H : Subgroup w328301) {C : Set X} (hC : w248633 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : w248633 F := (w822078 (H : Set w328301)).1.w014900 (w822078 (H : Set w328301)).2
  have hD : w248633 D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [w773943 h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [w179507 (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (w441289 hF u) h hH]
  rw [← w024543 hF hfix
    (by simpa [w999090 hD hu] using (w576907 hD).dist_le_mul u (proj F u))]
  simpa using w441289 hD (proj F u) 1 H.one_mem

theorem w485007 {I I₀ : Finset v642603} (hd : Disjoint I I₀) {Z : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) {y : X} (hy : w964890 I y) {A : Set X} (hA : w248633 A)
    (h : ∀ (g : w328301) (J : Finset v642603), w205776 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    w831599 Z y ∈ A := by
  rw [← w699592 hd w512847 hy]
  convert w006293 (w604761 Z I₀) hA fun g ⟨J, w455624, w564648, hgd⟩ => h g J w455624 w564648 hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, w455624, w564648, hgd⟩ => hz g J w455624 w564648 hgd,
    fun hz g J w455624 w564648 hgd => hz g ⟨J, w455624, w564648, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset v642603}

theorem w150844 {x y y' : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w117804 W I y)
    (hy' : w117804 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (w890365 (B := ⟨1, I⟩) hN (by simpa [w036615.w662836] using hx) (by simpa [w036615.w932892] using hy)
    (by simpa [w036615.w932892] using hy')).1

theorem w449085 {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w117804 W I y)
    (u : W.M.F) : w248633 {w | w117804 W I w ∧ w530770 (x ⊞₂ y) u ≤ w530770 (x ⊞₂ w) u} := by
  have hK := (w720760 (W := W) I).1.w014900 (w720760 I).2
  refine ⟨(w720760 I).2.inter (isClosed_le continuous_const (w491093.comp
    ((w327532.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ w281695 w w' t = w281695 (x ⊞₂ w) (x ⊞₂ w') t := w626702 ht
    (by rw [w150844 hN hx hw.1 hg, w150844 hN hx hw.1 hw'.1, w525881 w w' ht])
    (by rw [w150844 hN hx hg hw'.1, w150844 hN hx hw.1 hw'.1, w038080 w w' ht])
  have := w135531 u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [w044525 u (x ⊞₂ w), w044525 u (x ⊞₂ w'), w044525 u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem w968396 (hd : Disjoint I I') {Z' : w131897 → Δ} (hZ' : DependsOn Z' (I' : Set v642603))
    {x y u : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w964890 I' y)
    (hu : ∀ (g : w328301) (J : Finset v642603), w205776 g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    w530770 (x ⊞₂ y) u ≤ w530770 (x ⊞₂ w831599 Z' y) u := by
  have hy' : w117804 W I y := hy.v187697 hd
  refine (w485007 hd.symm hZ' hy (w449085 hN hx hy' u) fun g J hg w513829 hJI =>
    ⟨hy'.g w513829 hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J w513829 hJI.symm, ← hu g J hg w513829 hJI, ← w497732, w446982]

theorem w766637 (hd : Disjoint I I') {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (hy : w964890 I' y) : w497544 I (x ⊞₂ y) = x ⊞₂ w962033 y := by
  obtain ⟨hp, hyp, -⟩ := w304560 (w070370 (X := W.M.F)).1 w070370.2 y
  have hp' : w964890 ∅ (w962033 y) := fun g _ _ _ => hp g
  have h0 := w450247 (Finset.disjoint_empty_right I) hN hx hp'
  refine w340780 (w070183 I).1 (w070183 I).2
    ((w070183 I).1.box _ hx _ fun g J w513829 _ => hp g) (fun v w573381 => ?_) ?_
  · simpa [w487753] using w968396 (Z' := fun _ : w131897 => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ w513829 hJI => w573381 g J w513829 hJI.symm
  · have := w828581 (x ⊞₂ w962033 y) x y; have := w828581 x x (w962033 y); have := w828581 y x (w962033 y)
    rw [w909958, h0, w044525 (x ⊞₂ w962033 y) x, w044525 (x ⊞₂ w962033 y) y,
      w044525 (x ⊞₂ y)] at *
    rw [w206583, h0] at *
    linarith [w450247 hd hN hx hy, w044525 y x, show w530770 y (w962033 y) = w225675 (w962033 y) ^ 2 from hyp]

end w357961.w080701.w894829
