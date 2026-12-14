module

public import P.M63323
public import P.M21302
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace w439130.w611278.w960669.w795571.v757890

open w439130.V.w618655 w364882.w006047

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem w632665 (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have w313712 : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have w759487 : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, w313712, Algebra.smul_def] using h
  refine ⟨V.2, V.1, w759487, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section w991617
variable {σ : Type}

theorem w418337 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem w069882 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 g q) :
    w596923 g' q :=
  ⟨hq.1.trans h, fun k => w814784 h (hq.2 k)⟩

theorem w533134 {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w596923 g P)
    (hQ : w596923 g' Q) : w596923 (2 * (g + g') + 1) (P * Q) := by
  classical
  have w795580 : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨w795580.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine w814784 ?_ (w418337 _ _ fun x _ => w248387 (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact w231464 _

theorem w503688 {g : ℕ} {φ : MvPolynomial σ ℤ} (h : v992012 g φ) (j : ℕ) :
    v992012 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem w620143 {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 b (M i j)) (i j : τ) :
    v992012 (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine w975226 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using w191211 (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact w231464 _
  · exact h _ _

end w991617

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem w306198 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem w465852 {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [w306198 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def v891008 (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem v018103 (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (v891008 κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [v891008, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem v535270 (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (v891008 κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [v891008, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w465852 (homogeneousComponent_isHomogeneous m N)]
  ring

def w293624 (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), v891008 κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem w743946 (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (w293624 κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, w293624, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, v535270, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def v820865 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem w844240 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (v820865 wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [v820865, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem w747929 (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (v820865 wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((w293624 κ c wt Q).coeff j) := by
  classical
  have hcoeff : (w293624 κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, w293624, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, v018103]
  rw [hcoeff, v820865, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [w465852 (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open w439130.w611278.w960669.w827218

theorem w235117 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (w382262 ℓ ρ θ u x j) = w382262 ℓ ρ θ u (φ ∘ x) j := by
  simp [w382262, w335257, map_sum, map_mul, map_pow, map_intCast]

theorem w250619 (C : w827218.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    w762582 C j = T * algebraMap K L (w382262 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := w235117 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, w762582, w382262, w382262, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [w335257, w223371, Function.comp, Option.elim, map_one]
  ring

theorem w019037 (C : w827218.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (w762582 C) Δ ≠ 0 := by
  have h : aeval (w762582 C) Δ = aeval (R := ℚ) (w762582 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem w165609 (C : w827218.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    w021680 C (P * Q) = w021680 C P * w021680 C Q := Polynomial.eval₂_mul _ _

theorem w584239 (C : w827218.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    w021680 C (P + Q) = w021680 C P + w021680 C Q := Polynomial.eval₂_add _ _

theorem w435152 (C : w827218.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    w021680 C (Polynomial.C a) = aeval (w762582 C) a := by simp [w021680]

theorem w719463 (C : w827218.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem w271144 (C : w827218.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (w719463 C).not_unit (by rw [hF]; exact isUnit_one)

theorem v472125 (C : w827218.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : w021680 C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (w719463 C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem w014367 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.w188650 g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.v904578 (hG.w397981 g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.v904578 h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem v537254 (hT : Transcendental K T) (C : w827218.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : w596923 g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (w826361 : v992012 g D) (hnum : ∀ o, w596923 g (num o)) (hD0 : D ≠ 0)
    (w706330 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, w021680 C (num o) = aeval (w762582 C) D * w223371 T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      v992012 (bound g) D' ∧ w596923 (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      w021680 C p * (w223371 T w none * w223371 T w (some a) * w223371 T w (some b)) = aeval (w762582 C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, w762582 C j = T * algebraMap K L (κ j) := ⟨_, w250619 C⟩
  have ht : w762582 C = fun j => T * algebraMap K L (κ j) := funext hκ
  have w000881 : ∀ Q, w021680 C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [w021680, ht, hy]
  have w984976 : w223371 T w none * w223371 T w (some a) * w223371 T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [w223371, Option.elim, map_mul]; ring
  have hD : aeval (w762582 C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, w465852 w706330]
  let P := num none * num (some a) * num (some b)
  have w595624 : w021680 C P = aeval (w762582 C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← w984976]; simp only [P, w165609, heval]; ring
  have w407867 : w021680 C P ≠ 0 := by
    rw [w595624]
    exact mul_ne_zero (pow_ne_zero _ (w019037 C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := v472125 C P w407867
  obtain ⟨p1, q, w759487, w577688, hqc⟩ := w632665 C.F P le_rfl le_rfl (w271144 C)
  have w298432 : w021680 C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have w744165 : aeval (w762582 C) (C.F.resultant P C.F.natDegree P.natDegree) = w021680 C q * w021680 C P := by
    have h := congrArg (w021680 C) w759487
    rw [w584239, w165609, w165609, w298432, w435152] at h
    rw [← h]; ring
  have w724196 : v891008 κ (C.F.resultant P C.F.natDegree P.natDegree) = w293624 κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, v535270, ← ht, w744165, map_mul, map_mul, w743946, ← w000881, w595624, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have w145672 : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply w019037 C hk
    rw [ht, w465852 (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have w960916 := congrArg (fun f => Polynomial.coeff f k) w724196
  simp only [v018103, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at w960916
  have w809222 : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at w960916
    exact w145672 w960916
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos w809222, Nat.add_sub_cancel] at w960916
  have hP : w596923 (10 * g + 3) P :=
    w069882 (by omega) (w533134 (w533134 (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have w023342 : ∀ i i', v992012 (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases w516890 C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact w231464 _
    · exact w814784 (by omega) (hF.2 k')
    · exact hP.2 k'
  have w773264 : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have w285842 : v992012 ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := w975226 _ w023342
    rw [Fintype.card_fin] at h1
    exact w814784 w773264 h1
  have hqb : ∀ i, v992012 ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, w413215, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := w271144 C; omega
    have h1 := w418337 (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := w620143 _ w023342 i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases w413215 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact w231464 _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact w814784 (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    v820865 C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact w814784 (by unfold bound; linarith) (w503688 w285842 _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((w577688.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [w844240, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, w844240]
      have w453659 := w266155 w826361 3
      split_ifs
      · exact w814784 (by unfold bound; linarith) (w248387 (w503688 (hqb i) _) w453659)
      · rw [zero_mul]; exact w231464 _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [w165609, w435152, map_pow, hD, w000881, w747929, w984976, ht,
      w465852 (homogeneousComponent_isHomogeneous _ _), w960916, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end w439130.w611278.w960669.w795571.v757890

namespace w439130.w611278.w960669.w795571

open w439130.V.w618655 w364882.w006047 v757890

public theorem inverse : v757890 := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num w826361 hnum hD0 w706330 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : w596923 g C.F := ⟨C.size.2.1.1.trans hsg, fun k => w814784 hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := v537254 hT C c0 hy hF D num w826361 hnum hD0 w706330 heval a b ha hb
  exact ⟨D', p, w814784 (w014367 hG g) h1, w069882 (w014367 hG g) h2, h3, h4, h5⟩

end w439130.w611278.w960669.w795571
