module
public import P.M93393
public import Q.M54411

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem w019039 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (w294026 c x F) = w294026 c (fun v => φ (x v)) F := by
  simp only [w294026, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem w747662 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (w634623 c x Θ a) = w634623 c (fun v => φ (x v)) (φ Θ) a := by
  simp only [w634623]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => w019039 φ c x F

variable {s : ℕ} {ν : Type}

theorem w860545 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w294026 c x (rename (Sum.map id Sum.inl) F) = w294026 c (fun i => x (.inl i)) F := by
  simp only [w294026, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem w423530 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w634623 c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = w634623 c (fun i => x (.inl i)) Θ a := by
  simp only [w634623, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => w860545 c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem w450928 (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (w294026 c x F).coeff 0 = w294026 c (fun v => (x v).coeff 0) F :=
  w019039 WittVector.constantCoeff c x F

theorem w386065 (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (w634623 c x Θ a).coeff 0 = w634623 c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  w747662 WittVector.constantCoeff c x Θ a

theorem w936064 {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section w665400
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w494380 {n : ℕ} {a b : WittVector p S} (h : w647678 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem w816223 {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem w899065 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem w938948 {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact w548559.w189424 h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem w221768 {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : w300491 p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : v129527 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end w665400

section w475112
variable {Φ : Type} {s m : ℕ}

def w868176 : Φ ⊕ w650207 s m → v973332 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def w115536 : v973332 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem w997448 (a : Φ) : (w868176 (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem w942142 (v : Option (Fin s) × Fin (m + 1)) :
    (w868176 (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem w601868 (i : Fin s) :
    (w868176 (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def w502286 (D : ℕ) (R : MvPolynomial (Φ ⊕ w650207 s m) K) :
    v129527 K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single w115536 (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) +
    Finsupp.mapDomain w868176 b) (R.coeff b)

theorem w799708 {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : w650207 s m → A)
    (b : Φ ⊕ w650207 s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem w823062 {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ w650207 s m) K)
    (hR : w548559.w821299 (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) D R)
    (g : v973332 (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : w650207 s m → A)
    (hg : ∀ i, g (w868176 i) = Sum.elim (fun a => g w115536 * v a) L i) :
    aeval g (w502286 D R) = g w115536 ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [w502286, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g w115536 ^ D = g w115536 ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) *
      g w115536 ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [w799708, hD]
  ring

theorem w951374 (p : ℕ) [Fact p.Prime] {ι : Type} (v : v973332 fun _ : ι => m + 1) :
    w269440 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem w724897 (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (w350689 : a ≤ 1)
    (w472615 : ∀ y, ω (.inl y) = a) (w546538 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ w650207 s m) :
    ω (w868176 i).1.1 * w269440 p (w868176 i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) i : ℝ) + (Sum.elim 0 (w112940 p) i : ℕ)) / (p : ℝ) ^ m := by
  have w527694 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [w951374]
  rcases i with a' | v | i
  · rw [w997448]
    simp [w472615, div_eq_mul_inv]
  · rw [w942142]
    simp only [Sum.elim_inr, Sum.elim_inl, w112940, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (w546538 _).2) w527694.le
  · rw [w601868]
    simp only [Sum.elim_inr, w472615, w112940, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right w350689 w527694.le

theorem w517801 (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ w650207 s m) K)
    (hD : w548559.w821299 (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) D R) (hκ : w548559.w821299 (Sum.elim 0 (w112940 p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (w350689 : a ≤ 1) (w472615 : ∀ y, ω (.inl y) = a)
    (w546538 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    w502286 D R ∈ w271546 p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have w527694 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine w606670.2 fun e he => ?_
  rw [w502286, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have w681963 := mem_support_iff.2 w713276
  rw [Finset.mem_singleton.1 (support_monomial_subset w681963), w763942]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b
  set w234013 := Finsupp.weight (Sum.elim 0 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b
  have w254445 : v957260 p ω (Finsupp.single (w115536 (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [v957260, Finsupp.weight_single, w951374]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [w472615, nsmul_eq_mul, pow_zero]
    ring
  have w428092 : v957260 p ω (Finsupp.mapDomain w868176 b) ≤ (a * W₁ + w234013) / (p : ℝ) ^ m := by
    simp only [v957260, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * w269440 p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + w234013) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) i : ℝ) + (Sum.elim 0 (w112940 p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, w234013, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (w724897 p ω a w350689 w472615 w546538 i) (Nat.cast_nonneg _)
  rw [w254445]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (w234013 : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + v957260 p ω (Finsupp.mapDomain w868176 b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + w234013) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + w234013) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) w527694.le

end w475112

section algebra
variable {R : Type} [CommRing R]

theorem w750064 {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : w634623 c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem w863932 {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem w617375 {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem w618154 {D dl U t y Z z w452882 w639849 w942028 w963049 : R} {a b f670928 en ε : ℕ} (hab : b + en = a + f670928 + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * w942028)
    (hz : D * Z = z) (w911673 : dl * U ^ f670928 * z = D * U ^ en * w963049) (w498175 : dl * w452882 = w942028) (hGf : dl * w639849 = w963049)
    (hinv : w639849 * w452882 = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * w452882 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * w498175)
  have e2 : U ^ f670928 * Z = U ^ en * w639849 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ f670928 * hz + w911673 - D * U ^ en * hGf)
  refine (hU.pow (a + f670928)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ f670928 * Z) * e1 + U ^ b * w452882 * e2 + U ^ b * U ^ en * hinv

theorem w217819 {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem w928081 {D dl U Z z Ξ w376121 : R} {f670928 en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (w911673 : dl * U ^ f670928 * z = D * U ^ en * Ξ) (hχ : dl * w376121 = Ξ) : w376121 * U ^ en = U ^ f670928 * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ f670928) * hz - w911673 + D * U ^ en * hχ)

theorem w114034 {U w430436 β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (w137697 : U ^ (N * q) * w430436 = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : w430436 = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [w137697, pow_mul G, ← hβ]
  ring

end algebra

end w439130.w966260.w738162
