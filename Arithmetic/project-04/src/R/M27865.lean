import Mathlib
import R.M98547
import R.M57058
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

section w676290

variable {X : Scheme.{u}}

theorem w129261.w206739 (s : w129261 X) (i : ℕ) :
    s.v105279 (le_refl i) = 𝟙 (s.v482225 i) := by
  rw [s.w699918]
  simp

def w129261.v392068 (s : w129261 X) {i j : ℕ} (h : i = j) : s.v482225 i ≅ s.v482225 j :=
  eqToIso (congrArg s.v482225 h)

theorem w129261.w955194 (s : w129261 X) {i j : ℕ} (h : i = j) :
    (s.v392068 h).hom ≫ s.w011900 j = s.w011900 i := by
  subst h
  simp [w129261.v392068]

end w676290

structure w158648 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : w129261 T)
    (s : w129261 S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.v482225 i ≅ (pullback φ (s.w011900 (reindex i)) : Scheme.{u}))
  w874424 : reindex s'.length = s.length
  w295079 : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.w011900 i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.w011900 (reindex i)) = s'.w011900 i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.w011900 (reindex i)))

theorem w502357 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : w129261 T)
    (s : w129261 S) (h : w543961 φ s' s) : Nonempty (w158648 φ s' s) := by
  unfold w543961 at h
  obtain ⟨r, e, hlt, hmono, hlen, w596202, hfst, w289653, w362383⟩ := h
  have w166507 : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.w011900 i))).support) := by
    intro i hi
    refine ⟨fun hj => (w596202 i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (w596202 i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, w166507, hfst, w362383⟩⟩

structure w541013 (k : Type u) [w317247 : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : w129261 X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, w129261 (cover.X i)
  isPullback : ∀ i : cover.I₀, w543961 (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  w246929 : ∀ i : cover.I₀,
    @w001512 k w317247 (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] w541013.finiteType

namespace w541013

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : w129261 X}

def v130345 (d : w541013 k f s) (i : d.cover.I₀) :
    w158648 (d.cover.f i) (d.seq i) s :=
  (w502357 (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def v182645 (d : w541013 k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.v130345 i).reindex

def w491791 (d : w541013 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).v482225 j ≅ (pullback (d.cover.f i) (s.w011900 (d.v182645 i j)) : Scheme.{u})) :=
  (d.v130345 i).iso j hj

theorem w874424 (d : w541013 k f s) (i : d.cover.I₀) :
    d.v182645 i (d.seq i).length = s.length :=
  (d.v130345 i).w874424

theorem w485872 (d : w541013 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.w491791 i j hj).hom ≫ pullback.fst (d.cover.f i) (s.w011900 (d.v182645 i j))
      = (d.seq i).w011900 j :=
  (d.v130345 i).iso_hom_fst j hj

theorem w769526 (d : w541013 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.v182645 i j)).comap
        ((d.w491791 i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.w011900 (d.v182645 i j))) :=
  (d.v130345 i).center_eq j hj

theorem w478302 (d : w541013 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.v182645 i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.w011900 j))).support) :=
  (d.v130345 i).w295079 j hj

theorem w834169 (d : w541013 k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.w011900 (d.v182645 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.v387898 : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.w011900 (d.v182645 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.w011900 s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.w011900 n) : Scheme.{u}))
      (d.w874424 i)
  have h2 : (pullback (d.cover.f i) (s.w011900 s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.v387898 : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.w440137.symm
  exact h1.trans h2

def v836489 (d : w541013 k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.v387898 : Scheme.{u})) :=
  (d.w491791 i (d.seq i).length le_rfl).trans (eqToIso (d.w834169 i))

private theorem w787692 {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem w735613 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem w232685 (d : w541013 k f s) (i : d.cover.I₀) :
    (d.v836489 i).hom ≫ pullback.fst (d.cover.f i) s.v387898 = (d.seq i).v387898 := by
  have hg : eqToHom (congrArg s.v482225 (d.w874424 i)) ≫ s.v387898
      = s.w011900 (d.v182645 i (d.seq i).length) := by
    rw [s.w440137]
    exact s.w955194 (d.w874424 i)
  have key := w787692 (d.cover.f i)
    (congrArg s.v482225 (d.w874424 i)) hg (d.w834169 i)
  have e1 : (d.v836489 i).hom
      = (d.w491791 i (d.seq i).length le_rfl).hom ≫ eqToHom (d.w834169 i) := rfl
  rw [e1, Category.assoc, key, d.w485872 i (d.seq i).length le_rfl,
    (d.seq i).w440137]

def w174448 (d : w541013 k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.v836489 i).hom ≫ pullback.snd (d.cover.f i) s.v387898

theorem w899011 (d : w541013 k f s) (i : d.cover.I₀) :
    d.w174448 i = (d.v836489 i).hom ≫ pullback.snd (d.cover.f i) s.v387898 :=
  rfl

theorem w854834 (d : w541013 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.w174448 i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.w899011 i]
  infer_instance

instance w234988 (d : w541013 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.w174448 i) :=
  d.w854834 i

theorem w159663 (d : w541013 k f s) (i : d.cover.I₀) :
    d.w174448 i ≫ s.v387898 = (d.seq i).v387898 ≫ d.cover.f i := by
  rw [d.w899011 i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.w232685 i]

theorem w368527 (d : w541013 k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.w174448 i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.v387898.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.v387898.base x), (d.v836489 _).inv.base p, ?_⟩
  have h2 : (d.v836489 (d.cover.idx (s.v387898.base x))).inv ≫
      d.w174448 (d.cover.idx (s.v387898.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.v387898.base x))) s.v387898 := by
    rw [d.w899011, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.v387898.base x))) s.v387898 : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [w735613] at h3
  exact h3.trans hp2

private theorem w227134 (d : w541013 k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.w174448 i) y = x :=
  fun x => d.w368527 x

def w374024 (d : w541013 k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.w174448 i) d.w227134
    (fun i => d.w854834 i)

theorem w273004 (d : w541013 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem w523433 (d : w541013 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((w541461 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((w541461 (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.w273004 i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end w541013

end w947660

end
