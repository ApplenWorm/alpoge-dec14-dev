import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w291976

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem w274453 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ w213331 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem v533992 {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (w713276 : ((w599833 F n).addSubgroupOf G).index ≠ 0) :
    ((w599833 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => w713276 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem w156632 (w709065 : w105661) (hfin : w342654)
    (w240005 : w242919) (w388012 : w761962) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : w437033 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ w213331 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = w213331 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = w124352 M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((w599833 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', w713276⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((w599833 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v533992 hle' w713276)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ w579846
    obtain ⟨G₁, hG₁⟩ := (w709065 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (w709065 F ι n M Φ {w}).2
    have h₁ := ih (fun v w573381 => ho v (Finset.mem_insert_of_mem w573381)) G₁ hG₁
    have h₂ := w240005 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (w274453 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', w713276⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG w579846
    have h₃ := w388012 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => w274453 hunit v) hG₁ hG₂
      w579846 (v533992 hle' w713276)
    have h₃' : (((w599833 F n).addSubgroupOf G₁).index : ℝ) *
        ((w599833 F n).addSubgroupOf G₂).index ≤ ((w599833 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end w291976

open w291976 in
theorem w535135 : w291976 := by
  intro hden w709065 hfin w240005 w388012 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := w709065 F ι n M Φ T
  obtain ⟨N, hN, w697278⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', w713276⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, w119982, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => w697278 a (hG ▸ ha) k)
  refine ⟨L, hdisc, w119982, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := w156632 w709065 hfin w240005 w388012 hst hunit G hG o T ho G' hG'
    have hmono : (((w599833 F n).addSubgroupOf G').index : ℝ) ≤
        ((w599833 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' w713276
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end w439130.w078010
