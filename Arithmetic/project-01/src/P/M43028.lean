import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma w253824 {W : Set A} (hW : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma w144574 {Y Z : Set A} (hY : v556251 X 𝓕 Y) (w512847 : v556251 X 𝓕 Z) :
    v556251 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := w512847
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma w462293 (hN : w937705 X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, v556251 X 𝓕 Y) :
    v556251 X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, w989219 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨w005232, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 w005232, fun W hW w598214 => ?_⟩
    rcases hW.2.2 _ _ hc.1 w005232 w598214 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma w216398 (hN : w937705 X 𝓕) (W : Set A) (hW : v556251 X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, w989219 X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra w713276
  obtain ⟨Y, ⟨w776505, hY⟩, w159613⟩ := hN.wf
    {Y | v556251 X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, w989219 X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, w713276⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | w569949
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, v556251 X 𝓕 Y₁ → v556251 X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨w776505, w569949, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, v556251 X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, w989219 X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z w512847 w079372
    by_contra hno
    have hle := w159613 ⟨w144574 w776505 w512847, hno⟩ Set.inter_subset_left
    exact w079372 fun x hx => (hle hx).2
  obtain ⟨w056375, hf₁, w731726, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨w002542, hf₂, w027689, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨w056375 ∪ w002542, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(w731726 D hD).1, (w731726 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(w027689 D hD).1, (w027689 D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma w374387 (hN : w937705 X 𝓕) (W : Set A) (hW : v556251 X 𝓕 W) :
    {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := w216398 hN W hW
  have w005232 : ∀ D ∈ 𝒟, v556251 X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY w853905 => ?_⟩
    obtain ⟨D, hD', w227441⟩ := (w462293 hN 𝒟 hf w005232).2 Y hY.1
      (he ▸ hY.2)
    exact w227441.trans (hM.2 hD' (w853905.trans w227441))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', w682920⟩ := (w462293 hN 𝒟 hf w005232).2 M hM.1.1
      (he ▸ hM.1.2)
    have w696391 : D ⊆ M := hM.2 (hD D hD') w682920
    exact (Set.Subset.antisymm w682920 w696391) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, w696391, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, w696391 hxD⟩

private lemma w531898 (hN : w937705 X 𝓕) (W : Set A) : BddAbove (v043199 X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, w673740⟩
  exact ⟨c, hc, fun i => ⟨(w673740 i).1, w253824 (w673740 i).1.1⟩⟩

private lemma w554663 (hN : w937705 X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (w531898 hN W') fun _ ⟨c, hc, w673740⟩ =>
    ⟨c, hc, fun i => ⟨(w673740 i).1, (w673740 i).2.trans h⟩⟩

private lemma w169033 (hN : w937705 X 𝓕) {W : Set A} (hW : w989219 X 𝓕 W) :
    IsGreatest (v043199 X 𝓕 W) (dim X 𝓕 W) := by
  have w713276 : (v043199 X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem w713276 (w531898 hN W), fun _ hm => le_csSup (w531898 hN W) hm⟩

private lemma w008958 {W W' : Set A} {n : ℕ} (hn : n ∈ v043199 X 𝓕 W)
    (hW' : w989219 X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ v043199 X 𝓕 W' := by
  obtain ⟨c, hc, w673740⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (w673740 k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(w673740 k).1, (w673740 k).2.trans h.subset⟩

private lemma w026120 (hN : w937705 X 𝓕) {W W' : Set A} (hW : w989219 X 𝓕 W)
    (hW' : w989219 X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (w531898 hN W') (w008958 (w169033 hN hW).1 hW' h))

theorem w840169 : w966260 := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => w144574, w374387 hN,
    w462293 hN, fun _ _ => w554663 hN,
    fun _ hW => ⟨w169033 hN hW, fun _ hW' => w026120 hN hW hW'⟩⟩

end w810138.F
