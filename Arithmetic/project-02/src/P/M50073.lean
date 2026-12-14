import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w364526

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem w631873 (k : w032377) [w030724 Ω F] {S : w753444 L} (M : w289150 Ω F S) (j : w205338 Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.w931005} (h : g ∈ M.v129527 β) : g ∈ (M.move j).v129527 β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.v412612 j).R := (k.w482450.w130204 Ω F _ g).mpr (h1 (x.v412612 j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.w482450.w130204 Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.w224517 β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end w364526

theorem w364526 : w101337 := by
  intro k w393974 w242880 w853601 L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := w393974 L Ω F t h C Φ
  obtain ⟨a, ha0, w947021⟩ := w853601 L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.w453110 h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : w267866 L t, ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b.1 M ∧ w077896 M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := w242880 L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ w140021 using hfm
  have w618899 : ∀ (b : w267866 L t) (i : (S₀ b).ι), Nonempty (w877358 L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.w482450.w807625 L ((S₀ b).K i))
  let R₀ : ∀ b : w267866 L t, Finset (S₀ b).w931005 := fun b =>
    (S₀ b).v259673 ∪ Finset.univ.image fun i => (⟨i, (w618899 b i).some⟩ : (S₀ b).w931005)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : w267866 L t, ∃ (S : w753444 L) (M : w289150 Ω F S), w690427 b.1 M ∧ w077896 M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, w549286 b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.w931005, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.v259673, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := w947021 b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', w739455, w789555⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.w453110 h).conj C'.N b' b fun x hx => (w789555 x hx).symm
      let j : w205338 Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.w144029 γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (w140021 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have w484256 : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').w931005), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (w140021 b').2 u hu β with h1 | h1
        · exact Or.inl (w364526.w631873 k _ j (w484256 u hu) h1)
        · exact Or.inr (w364526.w631873 k _ j (by rw [map_inv₀, w484256 u hu]) h1)
      · exact ⟨⟨i, (w618899 b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', w739455, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [w484256 u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end w439130.w893729.v084879
