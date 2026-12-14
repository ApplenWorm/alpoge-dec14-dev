import P.M28009
import P.M61397
import P.M35204
import P.M39654
import P.M66072

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)

namespace w112634

section w016305
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev w471956 (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  v129527 (v129527 (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def w197611 (R ι : Type) [CommRing R] :
    v129527 R (fun _ : ι => m + 1) →+* v129527 (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (w960450 fun v : v973332 (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def w309131 [DecidableEq κ] (k : κ) :
    v129527 (v129527 R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* w471956 R ι κ m :=
  (w960450 fun v : v973332 (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (w197611 p m R ι))

omit [Fact p.Prime] in
private theorem w678201 (r : R) :
    w197611 p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [w197611, RingHom.comp_apply, map_C, w960450, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem w896141 (v : v973332 fun _ : ι => m + 1) :
    w197611 p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [w197611, RingHom.comp_apply, map_X, w960450, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem w228443 [DecidableEq κ] (k : κ) (s : v129527 R fun _ : ι => m + 1) :
    w309131 p m k (C s : v129527 (v129527 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (w197611 p m R ι s) := by
  rw [w309131, RingHom.comp_apply, map_C, w960450, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem w150537 [DecidableEq κ] (k : κ) (v : v973332 fun _ : κ => m + 1) :
    w309131 p m k (X v : v129527 (v129527 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [w309131, RingHom.comp_apply, map_X, w960450, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem w179982 [DecidableEq κ] (k : κ)
    (g : v129527 (v129527 R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : v174850 fun _ : κ => m + 1)
    (c : v174850 fun _ : ι => m + 1) :
    ((w309131 p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((w731930 p I k : ℤ) -
        (Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [w309131, RingHom.comp_apply, w794535, coeff_map,
    w996895 I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    w197611, RingHom.comp_apply, w794535, coeff_map,
    w996895 c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [w731930, mul_one, mul_neg]
  ring

end w016305

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def v885381 (D : ℤ) : AddSubgroup (w471956 R ι κ m) :=
  v586479 (v586479 (w226569 R D))

private theorem w248387 {D E : ℤ} {g h : w471956 R ι κ m} (hg : g ∈ v885381 R ι κ m D)
    (hh : h ∈ v885381 R ι κ m E) : g * h ∈ v885381 R ι κ m (D + E) :=
  v433870 (fun _ hx _ hy => v433870 (fun _ ha _ hb => w881598 ha hb) hx hy) hg hh

private theorem w586498 {D E : ℤ} (h : D ≤ E) : v885381 R ι κ m D ≤ v885381 R ι κ m E :=
  w415933 (w415933 (w147588 h))

private theorem w234452 : (1 : LaurentPolynomial R) ∈ w226569 R 0 := by
  simpa using w716474 (1 : R)

private theorem w371156 {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ w226569 R D) :
    (C (C b) : w471956 R ι κ m) ∈ v885381 R ι κ m D :=
  v624167 (v624167 hb)

private theorem w449539 (v : v973332 fun _ : κ => m + 1) :
    (X v : w471956 R ι κ m) ∈ v885381 R ι κ m 0 :=
  w160424 (by simpa using v624167 (σ := v973332 fun _ : ι => m + 1) w234452) v

private theorem w340467 (v : v973332 fun _ : ι => m + 1) :
    (C (X v) : w471956 R ι κ m) ∈ v885381 R ι κ m 0 :=
  v624167 (w160424 w234452 v)

private theorem w230605 {D : ℤ} {g : w471956 R ι κ m} (hg : g ∈ v885381 R ι κ m D)
    (e : ℕ) : g ^ e ∈ v885381 R ι κ m (e * D) := by
  induction e with
  | zero => simpa using w371156 (R := R) (ι := ι) (κ := κ) (m := m) w234452
  | succ e ih =>
    rw [pow_succ]
    have := w248387 ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem w432943 {α : Type} (s : Finset α) (f : α → w471956 R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ v885381 R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ v885381 R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w371156 (R := R) (ι := ι) (κ := κ) (m := m) w234452
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w248387 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def w039531 : Subring (w471956 R ι κ m) where
  carrier := v885381 R ι κ m 0
  mul_mem' hg hh := by simpa using w248387 hg hh
  one_mem' := by simpa using w371156 (R := R) (ι := ι) (κ := κ) (m := m) w234452
  add_mem' := (v885381 R ι κ m 0).add_mem
  zero_mem' := (v885381 R ι κ m 0).zero_mem
  neg_mem' := (v885381 R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def w031559 (R ι κ : Type) [CommRing R] : R →+* w471956 R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def w194824 (R ι κ : Type) [CommRing R] : w300491 p κ (w471956 R ι κ m) :=
  w317477 p (fun _ : κ => m + 1) (v129527 (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def w346830 (R ι κ : Type) [CommRing R] : w300491 p ι (w471956 R ι κ m) :=
  w300491.map C (w317477 p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def w677060 (R ι : Type) [CommRing R] (k : κ) : WittVector p (w471956 R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : w471956 R ι κ m) *
    w194824 p m R ι κ k

variable (p m) in
private def w163124 (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    w300491 p ι (w471956 R ι κ m) := fun l =>
  WittVector.map (w031559 m R ι κ) (x l) + w346830 p m R ι κ l * w194824 p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (w031559 m R ι κ) (ν l k') *
      w194824 p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem w138818 (k : κ) :
    (w309131 p m k).comp (C.comp C) = w031559 m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [w228443, w678201, w031559]

omit [Fintype κ] in
private theorem w586447 [CharP (w471956 R ι κ m) p] (k k' : κ) :
    WittVector.map (w309131 p m k) (w317477 p (fun _ : κ => m + 1) (v129527 R fun _ : ι => m + 1) k') =
      if k' = k then w677060 p m R ι k else w194824 p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, w995281]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, w677060, w854782, w194824, w995281]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [w150537]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, w194824, w995281]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [w150537]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem w648126 [CharP (w471956 R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((w309131 p m k).comp C) (w317477 p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : w471956 R ι κ m) *
        w346830 p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, w854782, w346830, w300491.map, WittVector.map_coeff,
    w995281, w995281]
  split_ifs with hj
  · rw [RingHom.comp_apply, w228443, w896141, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem w447789 (k : κ) (r : K) :
    w309131 p m k (algebraMap K (v129527 (v129527 R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (w471956 R ι κ m) r := by
  simp [w228443, w678201,
    LaurentPolynomial.algebraMap_apply]

private theorem w520305 [CharP (w471956 R ι κ m) p] (Q : w007973 K (m + 1) ι)
    (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    w309131 p m k (w578634 p m (w300491.map C x) (w673783 p m a k ν) Q) =
      ev K _ (fun l => w163124 p m x ν k l + (a l : WittVector p _) * w677060 p m R ι k)
        Q := by
  rw [w578634, w968919 _ (w447789 k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : w471956 R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : w471956 R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have w220781 : ∑ k' ∈ Finset.univ.erase k, WittVector.map (w309131 p m k)
      (WittVector.map C (w673783 p m a k ν l k') *
        w317477 p (fun _ : κ => m + 1) (v129527 R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (w031559 m R ι κ) (ν l k') *
        w194824 p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have w713276 := Finset.ne_of_mem_erase hk'
    simp only [w673783, w713276, ↓reduceIte, map_mul, w414309, w138818,
      w586447]
  have hk : WittVector.map (w309131 p m k) (WittVector.map C (w673783 p m a k ν l k) *
      w317477 p (fun _ : κ => m + 1) (v129527 R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : w471956 R ι κ m) * w346830 p m R ι κ l) *
        w677060 p m R ι k := by
    simp only [w673783, ↓reduceIte, map_mul, map_add, map_natCast, w414309,
      w648126, w586447]
  simp only [w300491.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), w220781, hk, w414309,
    w414309, RingHom.comp_assoc, w138818, w163124, w677060]
  linear_combination (w346830 p m R ι κ l * w194824 p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def w106449 (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    v129527 (v129527 K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* w471956 R ι κ m :=
  eval₂Hom (aeval fun v : v973332 (fun _ : ι => m + 1) => (w163124 p m x ν k v.1.1).coeff v.1.2 :
      v129527 K (fun _ : ι => m + 1) →ₐ[K] w471956 R ι κ m).toRingHom
    fun v => (w677060 p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem w739647 (r : K) :
    algebraMap K (w471956 R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem w377032 (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : w106449 p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [w106449, MvPolynomial.algebraMap_eq]

private theorem w074884 [CharP (w471956 R ι κ m) p] (Q : w007973 K (m + 1) ι)
    (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    w106449 p m K x ν k (w578634 p m (w317477 p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (w163124 p m x ν k l) +
        (a l : WittVector p _) * w677060 p m R ι k) Q := by
  rw [w578634, w968919 _ (w377032 x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (w106449 p m K x ν k)
      (WittVector.map C (w317477 p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (w163124 p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, w995281, w951467]
    split_ifs with hj
    · simp [w106449]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (w106449 p m K x ν k)
      (w317477 p (fun _ : Unit => m + 1) (v129527 K fun _ : ι => m + 1) u) = w677060 p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, w995281]
    split_ifs with hj
    · simp [w106449]
    · rw [w677060, w854782, w194824, w995281]
      simp [hj]
  simp only [w300491.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem w237883 (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    w163124 p m x ν k l ∈ (WittVector.map (p := p) (w039531 R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (w031559 m R ι κ) w ∈
      (WittVector.map (p := p) (w039531 R ι κ m).subtype).range := fun w =>
    v467320.2 fun j => by
      rw [WittVector.map_coeff]
      exact w371156 (w716474 _)
  have hz : w346830 p m R ι κ l ∈
      (WittVector.map (p := p) (w039531 R ι κ m).subtype).range :=
    v467320.2 fun j => by
      rw [w346830, w300491.map, WittVector.map_coeff, w995281]
      split_ifs
      · exact w340467 _
      · rw [map_zero]
        exact (w039531 R ι κ m).zero_mem
  have hu : ∀ k', w194824 p m R ι κ k' ∈
      (WittVector.map (p := p) (w039531 R ι κ m).subtype).range := fun k' =>
    v467320.2 fun j => by
      rw [w194824, w995281]
      split_ifs
      · exact w449539 _
      · exact (w039531 R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem w771437 (g : v973332 (fun _ : ι => m + 1) → w471956 R ι κ m)
    (hg : ∀ v, g v ∈ w039531 R ι κ m) (q : v129527 K fun _ : ι => m + 1) :
    aeval g q ∈ w039531 R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, w739647]
    exact w371156 (w716474 _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem w726063 [CharP (w471956 R ι κ m) p] (k : κ) (j : ℕ) :
    (w677060 p m R ι k).coeff j ∈ v885381 R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [w677060, w854782]
  have h1 := w230605 (w371156 (ι := ι) (κ := κ) (m := m)
    (w045947 (R := R) 1)) (p ^ j)
  have h2 : (w194824 p m R ι κ k).coeff j ∈ v885381 R ι κ m 0 := by
    rw [w194824, w995281]
    split_ifs
    · exact w449539 _
    · exact (v885381 R ι κ m 0).zero_mem
  simpa using w248387 h1 h2

omit [Fact p.Prime] in
private theorem w090625 (γ : v174850 fun _ : Unit => m + 1) :
    ((w731930 p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [w731930, Finsupp.weight_apply, Finsupp.sum]

private theorem w096853 [CharP (w471956 R ι κ m) p] (x : w300491 p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : v129527 (v129527 K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, w731930 p γ () ≤ D) : w106449 p m K x ν k P ∈ v885381 R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [w106449, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := w771437 (K := K) _
    (fun v => v467320.1 (w237883 x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := w432943 γ.support
    (fun v => (w677060 p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => w230605 (w726063 k v.1.2) (γ v))
  rw [← w090625] at h2
  have h3 := w248387 h1 h2
  rw [zero_add] at h3
  exact w586498 (by exact_mod_cast hP γ hγ) h3

end Universal

end w112634

open w112634 in
theorem w542439 : w112634 := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (w471956 R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : w309131 p m k (w578634 p m (w300491.map C x) (w673783 p m a k ν) Q) ∈
      v885381 R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := w480998 (K := K) (n := m)
      (z := fun l => w163124 p m x ν k l + (a l : WittVector p _) * w677060 p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (w163124 p m x ν k l) +
        (a l : WittVector p _) * w677060 p m R ι k)
      (fun _ _ hj => (w399452 hj).symm) Q
    rw [w520305, e, ← w074884]
    exact w096853 x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have w639332 : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((w309131 p m k
      (w578634 p m (w300491.map C x) (w673783 p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [w179982] at w639332
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (w731930 p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := w639332 ((w731930 p I k : ℤ) -
    (Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end w439130.w078010

end

namespace w439130.w078010

theorem w550131 : w608364 :=
  w182180 w283253 w542439 w628840 w637058 w530968

end w439130.w078010
