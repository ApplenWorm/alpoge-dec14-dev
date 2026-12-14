import P.M94511
import P.M89509

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open w439130.v447140.v804606 (w006383 w311873 w809931)

namespace w430172
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem w794822 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem w242768 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact w794822 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem w165572 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ w213331 V Φ, z ∉ W := by
  obtain ⟨c, hc, w005232⟩ := w242768 V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact w005232 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem w608551 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ w213331 V Φ ∧ w109674 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ w213331 V Φ, y ∉ W ∧
      ∀ z ∈ w213331 V Φ, z ∉ W → w109674 V y ≤ w109674 V z := by
  obtain ⟨z₀, hz₀, w725627⟩ := w165572 V Φ S hΦ hW
  have hf : {z | (z ∈ w213331 V Φ ∧ z ∉ W) ∧ w109674 V z ≤ w109674 V z₀}.Finite :=
    (hfin (w109674 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, w072924⟩, w496919⟩, w159613⟩ :=
    Set.exists_min_image _ (w109674 V) hf ⟨z₀, ⟨hz₀, w725627⟩, le_rfl⟩
  refine ⟨y, hy, w072924, fun z hz w925840 => ?_⟩
  by_cases h : w109674 V z ≤ w109674 V z₀
  · exact w159613 z ⟨⟨hz, w925840⟩, h⟩
  · exact w496919.trans (not_le.mp h).le

end w430172

open w430172 in
theorem w108452 : w430172 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ w213331 V Φ, y ∉ U ∧
      ∀ z ∈ w213331 V Φ, z ∉ U → w109674 V y ≤ w109674 V z :=
    fun U hU => w608551 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU w747750 using hex
  set x : Fin s → Fin s → F := fun i => g (w006383 g i.val)
  have hrank := w311873 g hgU
  have w431676 := w809931 g
  have w713276 : ∀ k < s, w006383 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : w006383 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← w431676 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := w713276 k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => w747750 _ hk z hz ?_⟩
    rw [← w431676 k.val k.isLt.le]
    exact hzf

end w439130.w078010
