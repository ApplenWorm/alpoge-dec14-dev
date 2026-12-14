module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem w370928 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem w138917 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem w706588 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem w860570 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem w726848 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem w925668 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem w696572 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem w468011 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem w814171 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine w706588 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem w173535 (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (w439130.v447140.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w439130.v447140.wt]

theorem w734164 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (w861641 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    w860570 (w814171 p h) (by simpa using h.pow p)
  unfold w861641
  exact w706588 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def w390608 (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem w768646 {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : w390608 T u v Q j = 0 := by
  unfold w390608
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem w886368 {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (w390608 T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have w941877 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel w941877]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w390608, map_sum, Finset.sum_mul]

def w771718 (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := w390608 T u v Q j
  map_add' Q₁ Q₂ := by simp only [w390608, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [w390608, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section w543293
variable (p : ℕ) [Fact p.Prime]

theorem w876217 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    w697402 p l m Ψ ^ p = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Ψ) ^ p +
      C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Ψ) ^ p := by
  have : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (w646443 p) t) : w669257 p) ^ p = C (algebraMap (ZMod p) (w646443 p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [w697402, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem w230363 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    w988498 p a b l m Ψ = Polynomial.C (w697402 p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Ψ) -
        C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Ψ)) := by
  rw [w876217]
  simp only [w988498, w603970, w989800, map_add, map_sub, map_mul]
  ring

theorem w011614 {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (w439130.v447140.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (w869464 : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (w697402 p l m Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) g ∧
      (C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
        C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ)).IsWeightedHomogeneous
          (w439130.v447140.wt a b) (p * g + p * (a + b)) := by
  have hP : (w454857 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) δ := w696572 _ hΦ
  have hX : (pderiv 0 (w454857 p Φ)).IsWeightedHomogeneous (w439130.v447140.wt a b) (δ - a) := by
    simpa [w439130.v447140.wt] using w468011 hP 0
  have hY : (pderiv 1 (w454857 p Φ)).IsWeightedHomogeneous (w439130.v447140.wt a b) (δ - b) := by
    simpa [w439130.v447140.wt] using w468011 hP 1
  have hc : (w116538 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) (p * δ) :=
    w696572 _ (w734164 p hΦ)
  have hA : (C (b : w646443 p) * X 1 ^ p * w116538 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) (p * b + p * δ) :=
    w370928
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 1).pow p)).mul hc)
      (by simp [w439130.v447140.wt])
  have hB : (C (a : w646443 p) * X 0 ^ p * w116538 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) (p * a + p * δ) :=
    w370928
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 0).pow p)).mul hc)
      (by simp [w439130.v447140.wt])
  rcases w869464 with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [w697402]
      exact (w925668 hX _).add
        (w925668 (w370928 hY (by rw [hab])) _)
    · refine w860570
        (w925668 (w370928 hA ?_) _)
        (w925668 (w370928 hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [w697402]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact w925668 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact w726848 (w925668
          (w370928 hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [w697402]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact w925668 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact w925668 (w370928 hA (by zify [ha]; ring)) _

theorem w316241 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : w669257 p}
    (hh : h.IsWeightedHomogeneous (w439130.v447140.wt a b) 0) (w713276 : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [w173535] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => w713276 (by rw [hC, h0, map_zero])).map C

def w986759 (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem w264020 : Function.Injective w986759 := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [w986759] at h0 h1
  exact Prod.ext h0 h1

def w005356 (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev w067722 (a b E T : ℕ) : Type := (j : Fin (T + 1)) → w005356 p a b E j → w646443 p

def w346163 (a b E T : ℕ) (f : w067722 p a b E T) (j : Fin (T + 1)) : w669257 p :=
  ∑ q : w005356 p a b E j, monomial (w986759 q.1) (f j q)

def w430494 (a b E T : ℕ) : w067722 p a b E T →ₗ[w646443 p] w101355 p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (w346163 p a b E T f j)
  map_add' f g := by simp [w346163, Finset.sum_add_distrib]
  map_smul' c f := by simp [w346163, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem w831960 {a b E T : ℕ} (f : w067722 p a b E T) (j : Fin (T + 1)) :
    (w430494 p a b E T f).coeff j = w346163 p a b E T f j := by
  simp only [w430494, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem w510826 {a b E T : ℕ} (f : w067722 p a b E T) {j : ℕ} (hj : T < j) :
    (w430494 p a b E T f).coeff j = 0 := by
  simp only [w430494, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem w342050 {a b E T : ℕ} (f : w067722 p a b E T) : w239030 p a b E (w430494 p a b E T f) := by
  intro j
  by_cases w415066 : j < T + 1
  · have hc : (w430494 p a b E T f).coeff j = w346163 p a b E T f ⟨j, w415066⟩ := w831960 f ⟨j, w415066⟩
    rw [hc]
    constructor
    · refine w706588 _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold w005356 at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [w173535, ← hq.2]
        simp [w986759, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold w005356 at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [w510826 f (by omega)]
    exact ⟨w138917 rfl _, fun _ => rfl⟩

theorem w793953 {a b E T : ℕ} (f : w067722 p a b E T) : (w430494 p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => w510826 f (by exact_mod_cast hj)

theorem w621943 {a b E T : ℕ} {f : w067722 p a b E T} (hf : f ≠ 0) : w430494 p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : w101355 p => (P.coeff j).coeff (w986759 q.1)) h0
  simp only [w831960, Polynomial.coeff_zero, MvPolynomial.coeff_zero, w346163, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (w264020 he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem w589988 (a b E T : ℕ) : Module.finrank (w646443 p) (w067722 p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then w247045 a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (w005356 p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold w005356 w247045
  split_ifs <;> simp

theorem w039758 {a b E T w413722 j : ℕ} {u v : w669257 p} {Q : w101355 p} (hQ : w239030 p a b E Q)
    (hu : u.IsWeightedHomogeneous (w439130.v447140.wt a b) w413722)
    (w573381 : v.IsWeightedHomogeneous (w439130.v447140.wt a b) (w413722 + p * (a + b))) (hj : j ≤ T) :
    (w390608 T u v Q j).IsWeightedHomogeneous (w439130.v447140.wt a b) (E + T * w413722 - j * (w413722 + p * (a + b))) := by
  unfold w390608
  refine w706588 _ _ fun i hi => ?_
  have w941877 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact w138917 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact w138917 (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : w669257 p).IsWeightedHomogeneous (w439130.v447140.wt a b) 0 := by
    rw [← map_natCast (C : w646443 p →+* w669257 p)]
    exact isWeightedHomogeneous_C _ _
  refine w370928 ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((w726848 w573381).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * w413722 ≤ T * w413722 := Nat.mul_le_mul_right w413722 hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (w413722 + p * (a + b)) ≤ E + T * w413722 := by nlinarith
  zify [hE, w941877, hji, h3]
  ring

end w543293

theorem w107306 {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem w703753 (w279515 : w797495) (w749965 : w213354) (w813429 : w586370) : w876595 := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ w713276 hrel w869464 w725415
  have hh : (w454857 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) δ := w696572 _ hΦ
  have hlt : Module.finrank (w646443 p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → w646443 p) <
      Module.finrank (w646443 p) (w067722 p a b E T) := by
    rw [w589988, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact w725415
  by_cases hu : IsUnit (w454857 p Φ)
  · obtain ⟨f, hf, -⟩ := w107306
      (0 : w067722 p a b E T →ₗ[w646443 p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → w646443 p)) hlt
    exact ⟨w430494 p a b E T f, w621943 hf, w342050 f, w793953 f,
      0, 0, 0, fun _ => 0, w138917 rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (w316241 p ha hb (h0 ▸ hh) w713276)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have w865852 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have w016309 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, w573381⟩ := w011614 p l m hΦ w865852 w016309 w869464
  rw [w230363]
  have w046248 : (w697402 p l m Φ ^ p).IsWeightedHomogeneous (w439130.v447140.wt a b) (p * g) := by
    simpa using hg.pow p
  have w881007 : IsRelPrime (w697402 p l m Φ ^ p) (w454857 p Φ) := hrel.pow_left
  generalize w697402 p l m Φ ^ p = u at w046248 w881007 ⊢
  generalize (C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
    C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ)) = v at w573381 ⊢
  choose L hL using fun j : Fin (T + 1) => w279515 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (w454857 p Φ) ha hb hab hdvd w713276 hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((w771718 T u v j).restrictScalars (w646443 p)).comp (w430494 p a b E T))
  obtain ⟨f, hf, hF⟩ := w107306 F hlt
  refine ⟨w430494 p a b E T f, w621943 hf, w342050 f, w793953 f,
    u ^ T, T * (p * g), T, fun j => w390608 T u v (w430494 p a b E T f) j,
    by simpa using w046248.pow T, w881007.pow_left, fun j => ?_,
    w886368 u v (w793953 f)⟩
  beta_reduce
  by_cases w415066 : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (w039758 (w342050 f) w046248 w573381 w415066) hz
    rw [← mul_tsub]
    exact this
  · rw [w768646 (by omega)]
    exact dvd_zero _

end w439130.v447140.w851393
