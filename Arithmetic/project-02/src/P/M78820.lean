import P.M56032

noncomputable section

open DirectSum HomogeneousLocalization w439130.V.w052580

namespace w439130.w772194.w098202

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w838881 (Y : v827334 k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev v147945 (Y : v827334 k K) : Type := ⨁ d : ℕ, ↥(w838881 Y ^ d)

def v545618 (Y : v827334 k K) (d : ℕ) : Submodule k (v147945 Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(w838881 Y ^ d)) d)

variable (Y : v827334 k K)

lemma w147429 (d : ℕ) (v : ↥(w838881 Y ^ d)) : DirectSum.of _ d v ∈ v545618 Y d :=
  ⟨v, rfl⟩

instance w298539 : SetLike.GradedMonoid (v545618 Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(w838881 Y ^ d)) a b).symm⟩

def w546601 : v147945 Y →+ ⨁ d, v545618 Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(v545618 Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(w838881 Y ^ d)) d)).toAddMonoidHom

lemma w310379 (d : ℕ) (v : ↥(w838881 Y ^ d)) :
    w546601 Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(v545618 Y d)) d ⟨_, w147429 Y d v⟩ := by
  simp [w546601]
  rfl

instance v440553 : DirectSum.Decomposition (v545618 Y) where
  decompose' := w546601 Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [w310379]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact w310379 Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance w830044 : GradedRing (v545618 Y) where

lemma w663482 {d : ℕ} {a : v147945 Y} (ha : a ∈ v545618 Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def v080867 : v147945 Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => w838881 Y ^ d)

@[simp] lemma v026184 (d : ℕ) (v : ↥(w838881 Y ^ d)) : v080867 Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma w497968 {d : ℕ} {a : v147945 Y} (ha : a ∈ v545618 Y d) (h : v080867 Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := w663482 Y ha
  rw [v026184] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma w303240 (b : Fin (Y.M + 1)) : Y.x b ∈ w838881 Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def v724479 (b : Fin (Y.M + 1)) : v147945 Y := DirectSum.of _ 1 ⟨Y.x b, w303240 Y b⟩

lemma w408226 (b : Fin (Y.M + 1)) : v724479 Y b ∈ v545618 Y 1 := w147429 Y 1 _

@[simp] lemma w891213 (b : Fin (Y.M + 1)) : v080867 Y (v724479 Y b) = Y.x b := v026184 Y 1 _

end w439130.w772194.w098202
