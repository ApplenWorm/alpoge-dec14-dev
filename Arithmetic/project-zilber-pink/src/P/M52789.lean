module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev w529999 (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def w277173 (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def w663971 (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* w529999 ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (w277173 ι)

def w964890 (J : Finset ι) (f : w529999 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def w257541 [Fintype ι] (m : ℤ) (f : w529999 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure w496534 {κ : Type*} (n : ℕ) (c : Finset ι → κ → w529999 ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  w658189 : ∀ J l, w964890 J (c J l)

def w614657 [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → w529999 ι B) : Prop :=
  ∀ J l, w257541 (μ l) (c J l)

def w103277 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure w768258 (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace w768258

variable (C : w768258 ι B)

def w617093 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B) :
    Finset ι → Fin (C.rank j) → w529999 ι B :=
  fun J => ((C.diff j).map (w663971 ι B)).mulVec (c J)

def v387757 (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def w189907 (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def v288993 {B' : Type*} [CommRing B'] (φ : B →+* B') : w768258 ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def w219418 (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.w189907 (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev w582376 (d : ℤ) : Type _ :=
  C.w189907 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.w189907 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def w063404 (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → w529999 ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → w529999 ι B),
    w496534 n c → w614657 (C.v387757 q m) c → w496534 (n + 1) e →
      w103277 c = C.w617093 q e →
      ∃ (b : Finset ι → Fin (C.rank q) → w529999 ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → w529999 ι B),
        w496534 (n - 1) b ∧ w614657 (C.v387757 q m) b ∧
        w496534 n f ∧ w614657 (C.v387757 (q + 1) m) f ∧
        c = w103277 b + C.w617093 q f

end w768258

open Classical in
def w795137 (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def w732006 [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → w529999 ι B) : Finset ι → κ → w529999 ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases w573381 : vertex a ∈ K
        · simp [w573381] at ha
        · simp only [w573381, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end w439130.w611278.v100749
