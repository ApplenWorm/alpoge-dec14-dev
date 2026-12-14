module
public import P.M46970
public import P.M16806

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w273462
open MvPolynomial Matrix w439130.w056416

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem w698377 (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w229073 (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem w837788 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem w604000 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem w368248 {F G : w034115 g} (h : ∀ p : w144373 g, w999892.v080867 p F = w999892.v080867 p G) :
    F = G :=
  Subtype.ext (funext h)

theorem w130428 (c : w935068 g M) (p : w144373 g) :
    w999892.v080867 p (w252331 M c) = p.1 none * w667951 M (w144437 p.1) c :=
  w025360 M c p

theorem w108016 (E : Fin g → w935068 g M) (p : w144373 g) :
    w999892.v080867 p (w829896 M E) = p.1 none ^ (g + 2) * w652013 M (w144437 p.1) E :=
  w556697 M E p

variable (T : w651927 g M)

theorem w512148 (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : w935068 g M → w246527 g M → w246527 g M → w935068 g M →
  MvPolynomial (Option (w935068 g M)) ℤ}

def w260583 (R : w935068 g M → w246527 g M → w246527 g M → w935068 g M →
    MvPolynomial (Option (w935068 g M)) ℤ) (a : w935068 g M) (e e' : w246527 g M)
    (c : w935068 g M) : w034115 g :=
  aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w034115 g) (w794249 M)) (w252331 M))
    (R a e e' c)

theorem w088661 (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (w209312 T R U).E)
    (c : T.cone.θ) : T.ρ ((w209312 T R U).R a e e' c) =
      algebraMap (w034115 g) (w951984 g) (w260583 R (T.w693887 a) e e' (T.w693887 c)) := by
  change T.ρ (aeval _ (R (T.w693887 a) e e' (T.w693887 c))) = _
  unfold w260583
  rw [← w604000, ← w604000]
  congr 2
  funext o
  cases o with
  | none => simp [T.w898745, IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g)]
  | some b => simp [T.w527834]

theorem w674539 {s : ℕ} (hR : w631448 s R) (p : w144373 g) (a e e' c) :
    w999892.v080867 p (w260583 R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M (w144437 p.1)))
        (R a e e' c) := by
  show (w999892.v080867 p : w034115 g →+* ℂ) (aeval _ _) = _
  rw [← w604000, ← w837788 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show w999892.v080867 p (algebraMap ℂ (w034115 g) (w794249 M)) = p.1 none ^ 0 * w794249 M
    simp
  | some b =>
    show w999892.v080867 p (w252331 M b) = p.1 none ^ 1 * w667951 M (w144437 p.1) b
    rw [w130428, pow_one]

end w439130.w611278.w960669.w273462
