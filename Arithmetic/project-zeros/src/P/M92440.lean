module

public import P.M85227

@[expose] public section

noncomputable section
namespace w357961
namespace w820203

private theorem w005048 {I : Finset v642603} {ω ω' : v257026 v642603} (h : ∀ n ∈ I, ω n = ω' n) :
    w253013 I ω ω' := funext fun n => h n n.2

theorem w033510 {g : Equiv.Perm (v257026 v642603)} {S : Finset v642603} (hg : Renaming g S)
    (ω : v257026 v642603) {n : v642603} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem w324811 {g : Equiv.Perm (v257026 v642603)} {S I : Finset v642603} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : v257026 v642603) : w253013 I (g ω) ω :=
  w005048 fun _ hn => w033510 hg ω (Finset.disjoint_right.1 hd hn)

private theorem w221310 {g h : Equiv.Perm (v257026 v642603)} {S T : Finset v642603} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : v257026 v642603) {n : v642603} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (w324811 hh hd.symm ω)) ⟨n, hS⟩).trans
      (w033510 hh _ hn).symm
  · simp [w033510 hg _ hS, w033510 hh _ hn]

theorem w771767 {g h : Equiv.Perm (v257026 v642603)} {S T : Finset v642603} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (w221310 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact w221310 hg hh hd ω hn

theorem w959297 {s g : Equiv.Perm (v257026 v642603)} {T T' : Finset v642603} (hg : Renaming g T)
    (w365556 : (w253013 T).move s = w253013 T') (hoff : (v187697 T).move s = v187697 T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← w365556, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem w581793 {I J : Finset v642603} (h : I ⊆ J) : w253013 J ≤ w253013 I :=
  fun _ _ hab => w005048 fun n hn => congrFun hab ⟨n, h hn⟩

theorem w464933 {Z Z' : v973332 v642603} (h : Z ≤ Z') : w006465 Z ≤ w006465 Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset v642603)

def v959090 (S : Finset v642603) : Subgroup (w354531 v642603) :=
  w006465 (w253013 (I ∩ I')) ⊓ (w250782 (S \ (I \ I'))).subgroupOf (w354531 v642603)

variable {I I'}

theorem w179049 {S : Finset v642603} {g : w354531 v642603} :
    g ∈ v959090 I I' S ↔ g ∈ w006465 (w253013 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem w687445 : Monotone (v959090 I I') := fun _ _ hST _ hg =>
  w179049.2 ⟨(w179049.1 hg).1,
    (w179049.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem w858362 (S : Finset v642603) : v959090 I I' S ≤ w006465 (w253013 I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := w179049.1 hg
  refine w005048 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact w033510 h₂ ω (by simp [hn, hn'])

theorem w325795 (S : Finset v642603) {g : w354531 v642603} (hg : g ∈ w006465 (w253013 (I ∩ I'))) :
    ∃ s : w354531 v642603, s ∈ w006465 (w253013 I') ∧ (∀ h ∈ v959090 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ v959090 I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := v970255 (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, w399197⟩ :=
    w820164 σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : w354531 v642603 := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ w006465 (w253013 (I ∩ I')) :=
    fun ω => w324811 ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => w324811 ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine w771767 ht (w179049.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine w179049.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (w959297 hB (w399197 B).1 (w399197 B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun w513829 => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ w513829) (by simp [hn])

end w820203
end w357961
