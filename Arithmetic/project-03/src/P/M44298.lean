module
public import P.M71067

@[expose] public section

noncomputable section

namespace w439130.w611278.w459051

open MvPolynomial w439130.w611278 w439130.w611278.w121505

section w073423

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def w481290 (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem w472879 (n : ι) (v : ι → K) (w573381 : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ w986185 T m * m.prod (fun i e => w481290 T n v i ^ e) := by
  unfold w986185 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold w481290
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ w573381)]
  · simp

theorem w100764 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (w573381 : v n ≠ 0) (hD : ∀ m ∈ E.support, w986185 T m ≤ D) :
    eval₂ (Int.castRingHom K) v (w784842 T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (w481290 T n v) E := by
  unfold w784842
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), w472879 T n v w573381 m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem w846227 (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (w573381 : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (w506967 T n E) =
      v n ^ w554088 T E * eval₂ (Int.castRingHom K) (w481290 T n v) E :=
  w100764 T n _ E v w573381 fun _ hm => Finset.le_sup (f := w986185 T) hm

theorem w112727 (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (w784842 T n D E).support) :
    ∃ m₀ ∈ E.support, w986185 T' m = w986185 T' m₀ := by
  classical
  unfold w784842 at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold w986185
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end w073423

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def w047965 (ζ : w121505 𝒞 d₀ d' → ℤ) : w121505 𝒞 d₀ d' → ℚ := fun l =>
  if w761997 true l then ζ l / ζ (den true)
  else if w761997 false l then ζ l / ζ (den false)
  else if w376566 l then ζ l / ζ w197796 else ζ l

private theorem w172444 {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w617454 (ζ : w121505 𝒞 d₀ d' → ℤ) :
    w481290 w376566 w197796 (w481290 (w761997 false) (den false)
      (w481290 (w761997 true) (den true) fun l => (ζ l : ℚ))) = w047965 ζ ∧
    w481290 (w761997 true) (den true) (w481290 (w761997 false) (den false)
      (w481290 w376566 w197796 fun l => (ζ l : ℚ))) = w047965 ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [w481290, w047965, w761997, w376566, den, w197796]

theorem w594084 (ζ : w121505 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ w197796 ≠ 0) (E : w433030 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (w146543 E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (w047965 ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : w481290 (w761997 true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [w481290, w761997, den]
  have e₃ : w481290 (w761997 false) (den false)
      (w481290 (w761997 true) (den true) fun l => (ζ l : ℚ)) w197796 = ζ w197796 := by
    simp [w481290, w761997, w197796]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have w315182 : ((ζ w197796 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold w146543
  rw [w172444, w846227 _ _ _ _ ?h1, w846227 _ _ _ _ ?h2,
    w846227 _ _ _ _ ?h3, (w617454 ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ w315182)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact w315182

theorem w372737 (ζ : w121505 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ w197796 ≠ 0) (E E' : w433030 𝒞 d₀ d') :
    ((eval ζ (w533594 E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (w554088 (w761997 true) E)
          (w554088 (w761997 true) E') *
        (ζ (den false) : ℚ) ^ max (w554088 (w761997 false) E)
          (w554088 (w761997 false) E') *
        (ζ w197796 : ℚ) ^ max (w554088 w376566 E)
          (w554088 w376566 E') *
        eval₂ (Int.castRingHom ℚ) (w047965 ζ) E := by
  have e₁ : ((ζ w197796 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : w481290 w376566 w197796 (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [w481290, w376566, den]
  have e₃ : w481290 (w761997 false) (den false)
      (w481290 w376566 w197796 fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [w481290, w761997, w376566, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ w376566 (den false : w121505 𝒞 d₀ d') ∧
      ¬ w376566 (den true : w121505 𝒞 d₀ d') ∧
      ¬ w761997 false (den true : w121505 𝒞 d₀ d') := by
    simp [w376566, w761997, den]
  unfold w533594
  rw [w172444, w100764 _ _ _ _ _ ?v1 ?d1, w100764 _ _ _ _ _ ?v2 ?d2,
    w100764 _ _ _ _ _ ?v3 ?d3, (w617454 ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := w986185 _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := w112727 _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := w986185 _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := w112727 _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := w112727 _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := w986185 _) hm₀)

end Values

section Norms

open Polynomial

theorem w564901 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (w167703 c d h i) = w167703 (c.map f) d (h.map f) i := by
  simp only [w167703]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem w655537 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (w880696 c d h) = w880696 (c.map f) d (h.map f) := by
  simp only [w880696]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [w410636, w564901 f hc]

theorem w130489 {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : w167703 (minpoly K θ) d h i = 0 := by
  simp only [w167703]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem w000027 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have w795580 : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' w795580, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem w794669 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    w880696 (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [w880696]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    w000027 b hb]
  simp [w410636, w167703, mul_comm]

end Norms

section Homogeneous

theorem w754421 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem w481807 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [w754421 w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def w322544 {𝒞 : Cone} {d₀ d' : ℕ} (ζ : w121505 𝒞 d₀ d' → ℤ) : w433030 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (w047965 ζ)

def w479758 {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (w433030 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (w322544 ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem w797366 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (w433030 𝒞 d₀ d')) :
    w479758 ζ θ h = Polynomial.aeval θ (h.map (w322544 ζ)) := rfl

@[simp] theorem w157069 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L') (p : w433030 𝒞 d₀ d') :
    w479758 ζ θ (Polynomial.C p) = algebraMap ℚ L' (w322544 ζ p) := by
  simp [w797366]

@[simp] theorem w452458 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L') :
    w479758 ζ θ (Polynomial.X) = θ := by
  simp [w797366]

@[simp] theorem w333731 (ζ : w121505 𝒞 d₀ d' → ℤ) (l : w121505 𝒞 d₀ d') :
    w322544 ζ (X l) = w047965 ζ l := by
  simp [w322544]

theorem w573689 (ζ : w121505 𝒞 d₀ d' → ℤ) {c : Bool} {l : w121505 𝒞 d₀ d'}
    (hl : w761997 c l) : w047965 ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [w761997] at hl
  subst hl
  cases c' <;> simp [w047965, w761997, den]

theorem w984616 (ζ : w121505 𝒞 d₀ d' → ℤ) {l : w121505 𝒞 d₀ d'}
    (hl : w376566 l) : w047965 ζ l = ζ l / ζ w197796 := by
  rcases l with _ | (_ | _) | _ <;> simp [w376566] at hl
  simp [w047965, w761997, w376566]

@[simp] theorem w346546 (ζ : w121505 𝒞 d₀ d' → ℤ) (c : Bool) :
    w047965 ζ (den c) = ζ (den c) := by
  simp [w047965, w761997, w376566, den]

theorem w441258 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → w433030 𝒞 d₀ d') (hw : ∀ k, w322544 ζ (w k) = (N k : ℚ) / n)
    (hα : w457685 θ n N α) : w479758 ζ θ (w591450 w) = α := by
  rw [hα, w591450]
  simp [map_sum, hw]

theorem w418263 (ζ : w121505 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → w433030 𝒞 d₀ d')
    (hprim : w479758 ζ θ' (w114471 c) = algebraMap L L' θ)
    (hw : ∀ k, w322544 ζ (w k) = (N k : ℚ) / n) (hα : w457685 θ n N α) :
    w479758 ζ θ' (w130527 c w) = algebraMap L L' α := by
  rw [hα, w130527]
  simp [map_sum, hw, hprim]

theorem w925451 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (w433030 𝒞 d₀ d')) :
    w479758 ζ θ (p.comp q) = Polynomial.aeval (w479758 ζ θ q) (p.map (w322544 ζ)) := by
  simp [w797366, Polynomial.map_comp, Polynomial.aeval_comp]

theorem w212200 (ζ : w121505 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (w433030 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w479758 ζ θ (aeval x G) = aeval (fun v => w479758 ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w225616 (ζ : w121505 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = w091359 d' (ζ (den c)) (fun k => ζ (w572915 c k))) :
    (w026991 c).map (w322544 ζ) = minpoly ℚ θ := by
  rw [h, w026991, w091359]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, w333731]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w573689 ζ (c := c) (l := w572915 c k) (by simp [w761997, w572915])]

theorem w507366 [Algebra ℚ L] (ζ : w121505 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = w091359 d₀ (ζ (den c)) (fun k => ζ (w754674 c k))) :
    (w335294 c).map (w322544 ζ) = minpoly ℚ θ := by
  rw [h, w335294, w091359]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, w333731]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w573689 ζ (c := c) (l := w754674 c k) (by simp [w761997, w754674])]

theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [w026991]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end w439130.w611278.w459051
