module

public import P.M85227

@[expose] public section

noncomputable section
namespace w357961
namespace w820203

theorem w033510 {g : Equiv.Perm (v257026 v642603)} {S : Finset v642603} (hg : Renaming g S) (ω : v257026 v642603)
    {n : v642603} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem w324811 {g : Equiv.Perm (v257026 v642603)} {S I : Finset v642603} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : v257026 v642603) : w253013 I (g ω) ω :=
  funext fun n => w033510 hg ω (Finset.disjoint_right.1 hd n.2)

private theorem w221310 {g h : Equiv.Perm (v257026 v642603)} {S T : Finset v642603} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : v257026 v642603) {n : v642603} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [w033510 hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (w324811 hh hd.symm ω)) ⟨n, hS⟩
  · rw [w033510 hg _ hS, w033510 hg _ hS, w033510 hh _ hn]

theorem w771767 {g h : Equiv.Perm (v257026 v642603)} {S T : Finset v642603} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (w221310 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact w221310 hg hh hd ω hn

theorem w959297 {s g : Equiv.Perm (v257026 v642603)} {T T' : Finset v642603} (hg : Renaming g T)
    (w365556 : (w253013 T).move s = w253013 T') (hoff : (v187697 T).move s = v187697 T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← w365556, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change v187697 T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change w253013 T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem w581793 {I J : Finset v642603} (h : I ⊆ J) : w253013 J ≤ w253013 I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem w464933 {Z Z' : v973332 v642603} (h : Z ≤ Z') : w006465 Z ≤ w006465 Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset v642603)

def v959090 (S : Finset v642603) : Subgroup (w354531 v642603) :=
  w006465 (w253013 (I ∩ I')) ⊓ (w250782 (S \ (I \ I'))).subgroupOf (w354531 v642603)

variable {I I'}

theorem w179049 {S : Finset v642603} {g : w354531 v642603} :
    g ∈ v959090 I I' S ↔ g ∈ w006465 (w253013 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem w687445 : Monotone (v959090 I I') := fun _ _ h _ hg =>
  w179049.2 ⟨hg.1, (w179049.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem w858362 (S : Finset v642603) : v959090 I I' S ≤ w006465 (w253013 I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, w994600⟩ := w179049.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact w033510 w994600 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem w325795 (S : Finset v642603) {g : w354531 v642603} (hg : g ∈ w006465 (w253013 (I ∩ I'))) :
    ∃ s : w354531 v642603, s ∈ w006465 (w253013 I') ∧ (∀ h ∈ v959090 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ v959090 I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, w236211, w215328, supp⟩ := v970255 (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, w399197⟩ := w820164 σ (fun n => congrArg (· + 2) (size n)) _ supp
  have w071493 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    w215328.mono_right (hB.trans Finset.subset_union_left)
  have w990904 : (⟨s, _, hs⟩ : w354531 v642603) ∈ w006465 (w253013 I') := w324811 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      w071493 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, w990904, fun h hh => Subtype.ext ?_, T.image σ, w179049.2 ⟨?_, ?_⟩⟩
  · refine w771767 hs (w179049.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, w071493 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have w874710 := w464933 (w581793 (Finset.inter_subset_right (s₁ := I))) w990904
    exact mul_mem (mul_mem w874710 hg) (inv_mem w874710)
  · have w077125 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn w513829 => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm v642603 => τ t) w236211
      exact Finset.disjoint_left.1 (w071493 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, w513829, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint w077125]
    exact w959297 hT (w399197 T).1 (w399197 T).2

end w820203
end w357961
