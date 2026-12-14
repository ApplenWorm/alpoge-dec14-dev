import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w545783

open MvPolynomial w439130.V.w052580

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem w560446 (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem w465852 {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [w560446, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem v498324 {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem w987942 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := v498324 hd
    omega)

theorem w734370 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [w560446]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := v498324 hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section w289150

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : v827334 L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def w260169 : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem w483615 {a : K} :
    a ∈ X.w667821 b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [v827334.w667821, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def w938451 (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem w662109 (w721472 : w260169 X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : w938451 X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [w938451, dite_eq_left_of_eq_true (eq_true h)]
  exact w721472 _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def v054334 (w721472 : w260169 X b u) : X.w667821 b →ₐ[L] L where
  toFun s := w938451 X b u s
  map_one' := by simpa using w662109 w721472 (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (w483615 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (w483615 X b).1 t.2
    rw [Subalgebra.coe_mul, w662109 w721472 (P := P * Q) (by rw [map_mul, hP, hQ]), w662109 w721472 hP,
      w662109 w721472 hQ, map_mul]
  map_zero' := by simpa using w662109 w721472 (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (w483615 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (w483615 X b).1 t.2
    rw [Subalgebra.coe_add, w662109 w721472 (P := P + Q) (by rw [map_add, hP, hQ]), w662109 w721472 hP,
      w662109 w721472 hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, w662109 w721472 (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def v113605 (w721472 : w260169 X b u) : PrimeSpectrum (X.w667821 b) :=
  ⟨RingHom.ker (v054334 X b u w721472), RingHom.ker_isPrime _⟩

theorem w314188 (w721472 : w260169 X b u) : (v113605 X b u w721472).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (v054334 X b u w721472) fun c =>
    ⟨algebraMap L _ c, (v054334 X b u w721472).commutes c⟩

theorem w956529 (w721472 : w260169 X b u) {r : K} : r ∈ X.w461946 b (v113605 X b u w721472) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (w483615 X b).1 s.2
    obtain ⟨P, hP⟩ := (w483615 X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change w938451 X b u s = 0
    rw [w662109 w721472 hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (w483615 X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : w938451 X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [w662109 w721472 rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.w667821 b
      exact h ▸ (w483615 X b).2 ⟨P, rfl⟩

variable (X b u) in
def w369815 (r : K) : L := by
  classical
  exact if h : ∃ w418758 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u w418758.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) w418758.2 * r = aeval (fun i => X.x i / X.x b) w418758.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem w354150 (w721472 : w260169 X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    w369815 X b u r = aeval u P / aeval u S := by
  have h' : ∃ w418758 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u w418758.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) w418758.2 * r = aeval (fun i => X.x i / X.x b) w418758.1 :=
    ⟨(P, S), hS, h⟩
  rw [w369815, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := w721472 (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (w721472 : w260169 X b u) : v807956 (v113605 X b u w721472) →ₐ[L] L where
  toFun r := w369815 X b u r
  map_one' := by
    rw [OneMemClass.coe_one, w354150 w721472 (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (w956529 w721472).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (w956529 w721472).1 t.2
    rw [MulMemClass.coe_mul, w354150 w721472 hS h, w354150 w721472 hT h',
      w354150 w721472 (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, w354150 w721472 (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (w956529 w721472).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (w956529 w721472).1 t.2
    rw [AddMemClass.coe_add, w354150 w721472 hS h, w354150 w721472 hT h',
      w354150 w721472 (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change w369815 X b u (algebraMap L K c) = c
    rw [w354150 w721472 (P := C c) (S := 1) (by simp) (by simp)]
    simp

end w289150

theorem v044035 : w644813 := by
  intro cp L K _ _ _ X y b hy hb
  have w721472 : w260169 X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have w315725 : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨v113605 X b _ w721472, ev X b _ w721472, w314188 w721472, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, w471291, hr, w573381⟩
    have w471310 : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [w315725, w465852 hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) w471291
    have w708344 : aeval X.x H ≠ 0 := by
      intro h0
      apply w471310
      have := w721472 H 0 (by rw [hx, w465852 hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, w465852 hH, w465852 hG, hr]
      field_simp
    refine ⟨(w956529 w721472).2 ⟨G, H, w471310, hrel⟩, ?_⟩
    change w369815 X b _ r = v
    rw [w354150 w721472 w471310 hrel, w573381, w315725, w465852 hH,
      w465852 hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, w000881⟩
    obtain ⟨P, S, hS, hrel⟩ := (w956529 w721472).1 h
    have w597734 : w369815 X b _ r = v := w000881
    rw [w354150 w721472 hS hrel] at w597734
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have w634621 : S.totalDegree ≤ e := le_max_right _ _
    have w268958 : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := w721472 S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, w987942 b hPe, w987942 b w634621, ?_, ?_, ?_⟩
    · rw [w734370 b w634621 y hb, ← w315725]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [w734370 b hPe X.x hxb, w734370 b w634621 X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [w734370 b hPe y hb, w734370 b w634621 y hb, ← w315725, ← w597734]
      field_simp

end w545783

theorem w545783 : w644813 :=
  w545783.v044035

end w439130.w691679
