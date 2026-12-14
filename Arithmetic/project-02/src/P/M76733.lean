import P.M35447
import P.M96177

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField w647378

def w434236 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F), w546972 X →
  w236986 k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def v471466 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [w030724 k F]
  [w030724 k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def w807101 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), w856400 i.toRingHom j → ∀ X : Frame Ω' F', w546972 X

def w042895 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  (∀ c, algebraMap Ω F c ∈ w960936 Ω F ↔ c ∈ w265185 Ω F) ∧ Submodule.span Ω (w960936 Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ w960936 Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ w265185 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def v234420 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : w960936 Ω F →+* K),
    (∀ (c : Ω) (f : w960936 Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : w960936 Ω F, j f.1 = p f

def v240081 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∃ t ∈ w960936 Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def w881516 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], w073616 Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    v696127 L t → ∀ (N : v752461 L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def w088366 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], w073616 Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure w032377 : Prop where
  w482450 : w325526
  pairing : v436139
  derive : w723644
  w021343 : w836612
  ext : w541819
  w295041 : w451606
  w309107 : w620019
  w727026 : w492574
  square : v398232
  w860609 : w016665
  descend : w353198
  w393671 : w351413

def w822579 : Prop := w032377 → w434236
def w577324 : Prop := w032377 → v471466
def w246209 : Prop := w032377 → w807101
def w675147 : Prop := w032377 → w807101 → w042895
def w933725 : Prop := w032377 → w042895 → v234420
def w338771 : Prop := w032377 → w807101 → w042895 → v240081
def w440352 : Prop := w032377 → v475981 → w434236 → v471466 → w807101 → w042895 → v234420 → w881516
def w568664 : Prop := w032377 → w042895 → v240081 → w088366
def w709921 : Prop := w032377 → w807101 → w042895 → w277112

end w439130.w902588.v819083
