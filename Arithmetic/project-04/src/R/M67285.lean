import Mathlib
import R.M73645
import R.M97060
import R.M29553
import R.M55916
import R.M17658
import R.M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

noncomputable def w076794 {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem w202893 {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    w076794 f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [w076794]

theorem w292599 {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    w076794 f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, w202893, Category.assoc]

structure w403593 (k : Type u) [Field k] : Prop where
  w143103 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      w378854 J → w378854 (J.comap f)
  w196974 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (w076794 f D)
  w072948 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      w208929 p D → w208929 (f ≫ p) (D.comap f)

private theorem w799235 {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem w368645 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem w806557 {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← w368645, ← w368645, e]

private theorem w556939 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {w119018 w159559 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : w515323 A p₁ I₁ m w119018 Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : w119018 = w159559)
    (w512847 : Z₁ = Z₂) : w515323 A p₂ I₂ m w159559 Z₂ := by
  subst hp; subst hI; subst hM; subst w512847; exact h

private theorem w963718 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {w119018 w159559 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : w082766 A p₁ N₁ μ w119018 Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : w119018 = w159559)
    (w512847 : Z₁ = Z₂) : w082766 A p₂ N₂ μ w159559 Z₂ := by
  subst hp; subst hN; subst hM; subst w512847; exact h

private def w626092 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    w515323 V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def w332278 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    w082766 V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem w320657 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    w626092 W p I m Mem Z := by
  intro V f _hf
  refine w515323.w386966 ?_
  rw [w799235]
  exact Set.preimage_mono h

private theorem w398494 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    w332278 W p N μ Mem Z := by
  intro V f _hf
  refine w082766.w386966 ?_
  rw [w799235]
  exact Set.preimage_mono h

private theorem w799156 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : w626092 W p I m Mem Z := by
  intro V f _hf
  exact w515323.w865349 hm

private theorem w655892 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (w952903 : 2 ≤ μ) : w332278 W p N μ Mem Z := by
  intro V f _hf
  exact w082766.w865349 w952903

private theorem w232745 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (w952903 : m ≤ μ)
    (w512847 : ((Z.support : Set ↥W)) ⊆ w185976 N μ) (ih : w332278 W p N μ Mem Z) :
    w626092 W p I m Mem Z := by
  intro V f hf
  refine w515323.w276122 (M.comap f) (N.comap f) μ ?_ ?_ w952903 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.w918994]
  · rw [w799235]
    exact Set.preimage_mono hM
  · rw [w799235]
    intro y hy
    rw [w995370]
    exact le_trans ((w995370 N μ (f.base y)).mp (w512847 hy))
      (w924105 f N y)

private theorem w339139 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      w626092 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    w626092 W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [w799235] at h1
    exact h1
  refine w515323.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine w556939 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact w806557 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem w665077 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      w332278 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    w332278 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [w799235] at h1
    exact h1
  refine w082766.v492451 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine w963718 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact w806557 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem w877666 {k : Type u} [Field k] (w660186 : w403593 k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (w776185 : U'.toScheme.IdealSheafData)
    (h : w208929 (U'.ι ≫ p) w776185) :
    w208929 ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (w776185.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := w660186.w072948 (f ∣_ U') (U'.ι ≫ p) w776185 h
  have w033666 : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [w033666] at h2

private theorem w356324 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (w776185 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((w776185.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((w776185.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have w574061 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [w574061, w799235 (f ∣_ U') (K.comap U'.ι), w799235 (f ∣_ U') w776185]
  exact Set.preimage_mono h

private theorem w789483 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (w776185 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑w776185.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(w776185.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have w574061 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [w574061, w799235 (f ∣_ U') (K.comap U'.ι),
    w806557 (w202893 (f ∣_ U') w776185).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (w076794 (f ∣_ U') w776185).base.hom.continuous

private theorem w029032 {k : Type u} [Field k] (w660186 : w403593 k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (w776185 : U'.toScheme.IdealSheafData) (w094256 : w776185.subscheme.IdealSheafData)
    (h : w378854 w094256) :
    w378854 (w094256.comap (w076794 (f ∣_ U') w776185)) := by
  have : IsOpenImmersion (w076794 (f ∣_ U') w776185) :=
    w660186.w196974 (f ∣_ U') w776185
  exact w660186.w143103 (w076794 (f ∣_ U') w776185) w094256 h

private theorem w153782 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (w776185 : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (w094256 : w776185.subscheme.IdealSheafData)
    (h : ∀ x : ↥w776185.subscheme, (w776185.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : w776185.subscheme.Opens, x ∈ V₀ ∧
        w094256.comap V₀.ι = ((N.comap U'.ι).comap w776185.subschemeι).comap V₀.ι)
    (x : ↥(w776185.comap (f ∣_ U')).subscheme)
    (hx : ((w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (w776185.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (w094256.comap (w076794 (f ∣_ U') w776185)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (w776185.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : w076794 (f ∣_ U') w776185 ≫ w776185.subschemeι
      = (w776185.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := w202893 ..
  have w694113 : w076794 (f ∣_ U') w776185 ≫ w776185.subschemeι ≫ U'.ι
      = (w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have w004267 : (w776185.subschemeι ≫ U'.ι).base ((w076794 (f ∣_ U') w776185).base x)
      = f.base (((w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (w776185.comap (f ∣_ U')).subscheme ⟶ W => t.base x) w694113
  have hx' : (w776185.subschemeι ≫ U'.ι).base ((w076794 (f ∣_ U') w776185).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← w004267]
    exact hmem
  obtain ⟨V₀, w233381, w846249⟩ := h _ hx'
  refine ⟨(w076794 (f ∣_ U') w776185) ⁻¹ᵁ V₀, w233381, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((w076794 (f ∣_ U') w776185) ∣_ V₀)) w846249
  have w586233 : ((w076794 (f ∣_ U') w776185) ⁻¹ᵁ V₀).ι ≫ w076794 (f ∣_ U') w776185
      = ((w076794 (f ∣_ U') w776185) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have w734877 : ((w076794 (f ∣_ U') w776185) ⁻¹ᵁ V₀).ι ≫ (w776185.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((w076794 (f ∣_ U') w776185) ∣_ V₀) ≫ V₀.ι ≫ w776185.subschemeι ≫ U'.ι := by
    rw [← w694113, ← Category.assoc, w586233, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [w586233, w734877]
  exact hc

private theorem w656599 {k : Type u} [Field k] (w660186 : w403593 k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (w776185 : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (w094256 : w776185.subscheme.IdealSheafData)
    (h : w626092 w776185.subscheme (w776185.subschemeι ≫ (U'.ι ≫ p)) w094256 μ
      (⇑(w776185.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap w776185.subschemeι)) :
    w515323 (w776185.comap (f ∣_ U')).subscheme
      ((w776185.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (w094256.comap (w076794 (f ∣_ U') w776185)) μ
      (⇑((w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (w776185.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (w076794 (f ∣_ U') w776185) :=
    w660186.w196974 (f ∣_ U') w776185
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : w076794 (f ∣_ U') w776185 ≫ w776185.subschemeι
      = (w776185.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := w202893 ..
  have w694113 : w076794 (f ∣_ U') w776185 ≫ w776185.subschemeι ≫ U'.ι
      = (w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have w447797 : w076794 (f ∣_ U') w776185 ≫ (w776185.subschemeι ≫ U'.ι)
      = ((w776185.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact w694113
  refine w556939 (h _ (w076794 (f ∣_ U') w776185) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (w776185.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) w694113
    simpa only [Category.assoc] using h5
  · exact w806557 w447797 Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [w694113]

private theorem w829717 {k : Type u} [Field k] (w660186 : w403593 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), w208929 ((U z hz).ι ≫ p) (H z hz))
    (w055025 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (w208075 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (w979399 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (w948225 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = some w094256 → w378854 w094256)
    (w218904 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = some w094256 → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          w094256.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = some w094256 →
      w626092 (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) w094256 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    w332278 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [w799235] at h1
    exact h1
  refine w082766.v478784 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => w877666 w660186 f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => w356324 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (w055025 _ _))
    (fun y hy => w356324 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (w208075 _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun w094256 =>
      w094256.comap (w076794 (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have w108903 : J (f.base y) (hsup y hy) = none := by
      cases w513829 : J (f.base y) (hsup y hy) with
      | none => rfl
      | some w094256 =>
          rw [w513829] at hnone
          simp at hnone
    exact w789483 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (w979399 _ _ w108903)
  · intro y hy w295680 hsome
    cases w513829 : J (f.base y) (hsup y hy) with
    | none =>
        rw [w513829] at hsome
        simp at hsome
    | some w094256 =>
        rw [w513829] at hsome
        have w276914 : w094256.comap (w076794 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = w295680 := Option.some.inj hsome
        subst w276914
        exact w029032 w660186 f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) w094256 (w948225 _ _ w094256 w513829)
  · intro y hy w295680 hsome x hx
    cases w513829 : J (f.base y) (hsup y hy) with
    | none =>
        rw [w513829] at hsome
        simp at hsome
    | some w094256 =>
        rw [w513829] at hsome
        have w276914 : w094256.comap (w076794 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = w295680 := Option.some.inj hsome
        subst w276914
        exact w153782 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem w094256
          (w218904 _ _ w094256 w513829) x hx
  · intro y hy w295680 hsome
    cases w513829 : J (f.base y) (hsup y hy) with
    | none =>
        rw [w513829] at hsome
        simp at hsome
    | some w094256 =>
        rw [w513829] at hsome
        have w276914 : w094256.comap (w076794 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = w295680 := Option.some.inj hsome
        subst w276914
        exact w656599 w660186 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          w094256 (ih _ _ w094256 w513829)

private theorem w277283 {k : Type u} [Field k] (w660186 : w403593 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) :
    w626092 W p I m Mem Z :=
  w515323.rec (motive_1 := fun W p I m Mem Z _ => w626092 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => w332278 W p N μ Mem Z)
    (fun h => w320657 h)
    (fun hm => w799156 hm)
    (fun M N μ hI hM w952903 w512847 _ ih => w232745 M N μ hI hM w952903 w512847 ih)
    (fun U hU _ ih => w339139 U hU ih)
    (fun h => w398494 h)
    (fun w952903 => w655892 w952903)
    (fun U hU _ ih => w665077 U hU ih)
    (fun U hU H hH w055025 w208075 J w979399 w948225 w218904 _ ih =>
      w829717 w660186 U hU H hH w055025 w208075 J w979399 w948225 w218904 ih)
    h

private theorem w033296 {k : Type u} [Field k] (w660186 : w403593 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w082766 W p N μ Mem Z) :
    w332278 W p N μ Mem Z :=
  w082766.rec (motive_1 := fun W p I m Mem Z _ => w626092 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => w332278 W p N μ Mem Z)
    (fun h => w320657 h)
    (fun hm => w799156 hm)
    (fun M N μ hI hM w952903 w512847 _ ih => w232745 M N μ hI hM w952903 w512847 ih)
    (fun U hU _ ih => w339139 U hU ih)
    (fun h => w398494 h)
    (fun w952903 => w655892 w952903)
    (fun U hU _ ih => w665077 U hU ih)
    (fun U hU H hH w055025 w208075 J w979399 w948225 w218904 _ ih =>
      w829717 w660186 U hU H hH w055025 w208075 J w979399 w948225 w218904 ih)
    h

theorem w515323.w664295 {k : Type u} [Field k]
    (w660186 : w403593 k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    w515323 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  w277283 w660186 h V f inferInstance

theorem w082766.w664295 {k : Type u} [Field k]
    (w660186 : w403593 k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w082766 W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    w082766 V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  w033296 w660186 h V f inferInstance

theorem w515323.v243971 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z)
    (w660186 : w403593 k) (U : W.Opens) :
    w515323 U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.w664295 w660186 U.ι

theorem w082766.v243971 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w082766 W p N μ Mem Z)
    (w660186 : w403593 k) (U : W.Opens) :
    w082766 U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.w664295 w660186 U.ι

end w947660
