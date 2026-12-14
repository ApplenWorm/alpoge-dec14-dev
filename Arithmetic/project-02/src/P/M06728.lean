module
public import P.M81872

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A]

structure w712053 (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : w274735 p k, D (algebraMap (w274735 p k) A l) = 0

@[ext] structure w789119 (red : A →+* K) where
  hom : A →+* w274735 p K
  w312609 : ∀ u, w038842 (hom u) = red u
  w375067 : ∀ l : w274735 p k, hom (algebraMap (w274735 p k) A l) = v878620 (algebraMap k K) l

variable (K A) in
structure w794575 where
  red : A →+* K
  coord : A
  w539188 : ∀ l : w274735 p k, red (algebraMap (w274735 p k) A l) = algebraMap k K (w038842 l)
  w945283 : ∀ u, red u ≠ 0 → IsUnit u
  w846486 : ∀ D, w712053 p k red D → D coord = 0 → ∀ u, D u = 0
  w254683 : Nonempty (w789119 p k red)

variable {p k}

namespace w789119
variable {red : A →+* K}

def v645221 (φ : w789119 p k red) (u : A) : K := w934332 (φ.hom u)

theorem w421057 (φ : w789119 p k red) (u v : A) :
    φ.v645221 (u + v) = φ.v645221 u + φ.v645221 v + v978183 p (red u) (red v) := by
  simp only [v645221, map_add, w815689, w312609]

theorem w287647 [CharP K p] (φ : w789119 p k red) (u v : A) :
    φ.v645221 (u * v) = red u ^ p * φ.v645221 v + red v ^ p * φ.v645221 u := by
  simp only [v645221, map_mul, w576786, w312609]

theorem w335219 (φ : w789119 p k red) (l : w274735 p k) :
    φ.v645221 (algebraMap (w274735 p k) A l) = algebraMap k K (w934332 l) := by
  simp only [v645221, w375067, w068687]

theorem w937409 (φ : w789119 p k red) (x y : A) (Q : (w274735 p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (w413962 (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (w274735 p k)[X][Y] →ₐ[w274735 p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (v878620 (algebraMap k K)))) := by
    ext c <;> simp [φ.w375067]
  exact congr($h Q)

theorem w215138 [CharP K p] (φ φ' : w789119 p k red) :
    w712053 p k red fun u => φ'.v645221 u - φ.v645221 u where
  map_add u v := by simp only [w421057]; ring
  map_mul u v := by simp only [w287647]; ring
  map_algebraMap l := by simp only [w335219, sub_self]

end w789119

namespace w794575
variable (M : w794575 p k K A)

abbrev Lift : Type := w789119 p k M.red

abbrev v929462 : K := M.red M.coord

theorem w920808 (x y : A) (Q : (w274735 p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (w333576 Q) := by
  have h : M.red.comp (aevalAeval x y : (w274735 p k)[X][Y] →ₐ[w274735 p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom w038842)) := by
    ext c <;> simp [M.w539188]
  exact congr($h Q)

theorem w345017 (x : A) (Q : (w274735 p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map w038842) := by
  have h : M.red.comp (algebraMap (w274735 p k) A) = (algebraMap k K).comp w038842 :=
    RingHom.ext M.w539188
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem w819424 (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.w945283 u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem w134800 : w712053 p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.w539188, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + w011960 (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, w780401, add_zero, w157267,
          mul_comm (w011960 _) (φ.hom v), w157267, φ.w312609, φ.w312609, add_assoc, ← w136325]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, w136325]
        abel }
  w312609 u := by simp [φ.w312609]
  w375067 l := by
    simp [M.w539188, φ.w375067, zero_pow (Fact.out : p.Prime).ne_zero]

theorem w580389 (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).v645221 u = φ.v645221 u + ξ * d (M.red u) ^ p :=
  w292357 _ _

variable {d}

theorem w603344 {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.v645221 u = 0 := by
  obtain ⟨φ⟩ := M.w254683
  refine ⟨M.shift d φ (-φ.v645221 u / d (M.red u) ^ p), ?_⟩
  rw [w580389, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.v929462 = 1)
include hd

theorem w320729 {D : A → K} (hD : w712053 p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : w712053 p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.w134800 d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.v929462 from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.w846486 _ hE h0 u)

theorem w947995 (φ φ' : M.Lift) (u : A) :
    φ'.v645221 u - φ.v645221 u = d (M.red u) ^ p * (φ'.v645221 M.coord - φ.v645221 M.coord) :=
  M.w320729 hd (φ.w215138 φ') u

theorem w593274 {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.v645221 u = φ'.v645221 u) :
    φ = φ' := by
  have hc : φ'.v645221 M.coord - φ.v645221 M.coord = 0 := by
    have := M.w947995 hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine w789119.ext (RingHom.ext fun v => w493805 (by rw [φ.w312609, φ'.w312609]) ?_)
  have := M.w947995 hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end w794575
end w439130.w250134
