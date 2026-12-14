import Mathlib
import R.M29553
import R.M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

theorem w008030 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ w185976 N μ) ∧ w082766 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          w515323 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | w386966 h => exact Or.inl h
  | w865349 hm => exact Or.inr (Or.inl hm)
  | w276122 M N μ hI hM w952903 w512847 w632393 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, w952903, w512847, w632393⟩))
  | localize U hU w632393 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, w632393⟩))

theorem w914742 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ w185976 N μ) ∧ w082766 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          w515323 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    w515323 W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, w952903, w512847, w632393⟩ | ⟨U, hU, w632393⟩
  · exact w515323.w386966 h
  · exact w515323.w865349 h
  · exact w515323.w276122 M N μ hI hM w952903 w512847 w632393
  · exact w515323.localize U hU w632393

theorem w477429 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    w515323 W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ w185976 N μ) ∧ w082766 W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            w515323 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨w008030, w914742⟩

theorem w369027 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (w952903 : m ≤ μ)
    (w512847 : (Z.support : Set ↥W) ⊆ w185976 N μ)
    (w632393 : w082766 W p N μ Mem Z) :
    w515323 W p I m Mem Z := by
  refine w515323.w276122 M N μ hI ?_ w952903 w512847 w632393
  rw [hM]
  exact Set.empty_subset Mem

private theorem w209898 {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) :
    ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w515323 W p I m w149007 Z := by
  refine w515323.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w515323 W p I m w149007 Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w082766 W p N μ w149007 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem w149007 hsub
    exact w515323.w386966 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm w149007 _
    exact w515323.w865349 hm
  · intro W p I m Mem Z M N μ hI hM w952903 w512847 _ ih w149007 hsub
    exact w515323.w276122 M N μ hI (Set.Subset.trans hM hsub) w952903 w512847 (ih w149007 hsub)
  · intro W p I m Mem Z U hU _ ih w149007 hsub
    refine w515323.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' w149007) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem w149007 hsub
    exact w082766.w386966 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z w952903 w149007 _
    exact w082766.w865349 w952903
  · intro W p N μ Mem Z U hU _ ih w149007 hsub
    refine w082766.v492451 U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' w149007) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904 _ ih w149007 hsub
    refine w082766.v478784 U hU H hH w055025 w208075 J w979399 w948225 ?_ ?_
    · intro z hz w094256 w276914 x hx
      exact w218904 z hz w094256 w276914 x fun hmem => hx (hsub hmem)
    · intro z hz w094256 w276914
      exact ih z hz w094256 w276914 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' w149007)
        (Set.preimage_mono hsub)

theorem w483552 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem w149007 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ w149007)
    (h : w515323 W p I m Mem Z) :
    w515323 W p I m w149007 Z := by
  exact w209898 h w149007 hsub

private theorem w591121 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w082766 W p N μ Mem Z) :
    ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w082766 W p N μ w149007 Z := by
  refine @w082766.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w515323 W p I m w149007 Z)
    (fun W p N μ Mem Z _ => ∀ w149007 : Set ↥W, Mem ⊆ w149007 → w082766 W p N μ w149007 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem w149007 hs
    exact w515323.w386966 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm w149007 _
    exact w515323.w865349 hm
  · intro W p I m Mem Z M N μ hI hM w952903 w512847 _ ih w149007 hs
    exact w515323.w276122 M N μ hI (Set.Subset.trans hM hs) w952903 w512847 (ih w149007 hs)
  · intro W p I m Mem Z U hU _ ih w149007 hs
    exact w515323.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' w149007) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem w149007 hs
    exact w082766.w386966 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z w952903 w149007 _
    exact w082766.w865349 w952903
  · intro W p N μ Mem Z U hU _ ih w149007 hs
    exact w082766.v492451 U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' w149007) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904 _ ih w149007 hs
    refine w082766.v478784 U hU H hH w055025 w208075 J w979399 w948225 ?_ ?_
    · intro z hz w094256 w513829 x hx
      exact w218904 z hz w094256 w513829 x fun hm => hx (hs hm)
    · intro z hz w094256 w513829
      exact ih z hz w094256 w513829 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' w149007)
        (Set.preimage_mono hs)

theorem w411131 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem w149007 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ w149007)
    (h : w082766 W p N μ Mem Z) :
    w082766 W p N μ w149007 Z := by
  exact w591121 h w149007 hsub

end w947660
