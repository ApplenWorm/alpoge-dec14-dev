import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w594454

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma w343424 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (w439130.V.w052580.w172914 L p y) = v015178 D y := by
  rw [ev, w439130.V.w052580.w172914, exteriorPower.alternatingMapToDual_apply_ιMulti, v015178,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma w876761 {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (v489398 L c y) = ∑ a, c a * v015178 D (y a) := by
  simp [v489398, map_sum, map_smul, w343424]

lemma w261796 {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = v489398 L c y := by
  have w477261 := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [w477261]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [v489398, w439130.V.w052580.w172914]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [v489398]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [v489398, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [v489398, Finset.smul_sum, mul_smul]⟩

def v355417 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : w101243 D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma w415418 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : w101243 D z)
    (w : K) (k : Fin n) : (v355417 h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • v355417 h i := by
    rw [h.2 w]; simp [v355417]
  rw [e, Module.Basis.repr_sum_self]

lemma w947100 {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : w101243 D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((v355417 h).exteriorPower p).repr (v489398 L c y) s =
      ∑ a, c a * v015178 (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [v489398, map_sum, map_smul, smul_eq_mul, w439130.V.w052580.w172914,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, w415418, v015178]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end w594454

theorem w594454 : w521420 := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => w594454.w261796 ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h w513829 => ?_⟩⟩
  · have := congrArg (w594454.ev D) hf
    simpa [w594454.w876761] using this
  · refine ((w594454.v355417 h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [w594454.w947100, w594454.w947100]
    exact w513829 _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end w439130.w691679
