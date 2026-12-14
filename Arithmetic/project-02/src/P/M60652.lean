import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588.w750974

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def w480167 (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem w073238 (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • w480167 e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [w480167, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem w197810 (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem w706737 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : w430315 b ν e) (w681963 : w430315 b ν' e') :
    w430315 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (w480167 e e') := by
  intro a
  rw [w073238, w197810]
  exact congrArg₂ (· ⊔ ·) (he _) (w681963 _)

theorem w204285 {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (w681963 : LinearIndependent Ω e') : LinearIndependent Ω (w480167 e e') := by
  rw [Fintype.linearIndependent_iff] at he w681963 ⊢
  intro g hg k
  rw [w073238, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact w681963 _ hg.2 j

theorem w816425 {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (w480167 e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [w480167, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [w480167, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := w073238 e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem w116988 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : v885827 b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), w430315 b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, w041700⟩ := hW
  have hm : m = n := by
    rw [← v885827.v596929 w041700 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, w041700, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem w560338 (hN : w041818) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : v885827 b ν W) (hW' : v885827 b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (w681963 : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    w553964 (w907786 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (w480167 e e')) =
      w553964 (w907786 Ω ν e) + w553964 (w907786 Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := w116988 hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := w116988 hW' w681963 hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with w281082
  have hG : w480167 (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • w480167 f f' l := by
    funext k
    rw [w073238]
    induction k using Fin.addCases with
    | left i => simp [w281082, w480167]
    | right j => simp [w281082, w480167]
  rw [hG, (hN Ω (V × V') V b).w267048 _ _ _ G (w706737 hf hf'),
    (hN Ω V V b).w267048 _ _ _ g hf, (hN Ω V' V' b).w267048 _ _ _ g' hf', w281082,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    w309752 ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section w854257

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem w465236 {N N' : v752461 L t} (h : N.1 ≤ N'.1) {ν : w267866 L t → V → ℝ≥0} {e : Fin r → V}
    (hr : v801307 N ν e) : v801307 N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem w593448 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {ν' : w267866 L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : v801307 N ν e) (h' : v801307 N ν' e') :
    v801307 N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (w480167 e e') := by
  intro γ b b' hm a
  rw [w073238, w073238]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end w854257

end w750974

open w750974 in
theorem w270099 : w242441 := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, w217862⟩ := w621096 W
  obtain ⟨hi', w592597⟩ := w621096 W'
  obtain ⟨hs1, w110546, ⟨N₁, hr1⟩, w122121⟩ :=
    hB L Ω t hb V V' V'' ν _ (v929462 W) (by rw [w217862]; exact hν) hi
  obtain ⟨w344415, w469865, ⟨N₂, w367731⟩, w687105⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (v929462 W') (by rw [w592597]; exact hν') hi'
  rw [w217862] at w110546
  rw [w592597] at w469865
  have w477261 := w816425 w217862 w592597
  have hA : w092911 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', w681963⟩ := hν'.1 b
      exact ⟨r + r', w480167 e e', w816425 hs hs', w706737 he w681963⟩
    · have := N₁.2
      have := N₂.2
      let N : v752461 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, w480167 (v929462 W) (v929462 W'), w477261,
        w593448 (w465236 (N' := N) le_sup_left hr1)
          (w465236 (N' := N) le_sup_right w367731), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ w122121 w687105
      exact ⟨a, ha, fun b hb => w706737 (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, w999239, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (w480167 (v929462 W) (v929462 W'))
    (by rw [w477261]; exact hA) (w204285 hi hi')
  rw [w477261] at w999239
  rw [w999239, w110546, w469865, ← hML.w327158.add _ _ hs1 w344415]
  congr 1
  funext b
  exact w560338 hN (hν.1 b) (hν'.1 b) hi hi' w217862 w592597

end w439130.w902588
