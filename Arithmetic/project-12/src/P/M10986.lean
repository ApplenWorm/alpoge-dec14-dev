import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module

namespace w135757

section Helpers


def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w270189 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem v935861 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem w557184 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem w968866 {γ : Γ} (h : γ ≠ 0) : γ = mk (w553964 γ) (-w875373 γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, w553964, w875373]

theorem v558136 {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : v090508 p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : v090508 p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp


variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem w494408 (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [w968866 h0, hn, hr, neg_zero]

theorem w153970 (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have w675870 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [w675870, w494408 v hr hn hx, w494408 v hr hn hp0, w494408 v hr hn ht, v935861, w557184]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

end Helpers

section w075764

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure w075764 (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  w220534 : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem w075764.v665726 (h : w075764 K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem w075764.v078602 (h : w075764 K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.v665726, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have w759487 : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [w759487]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem w075764.pow (h : w075764 K w π e) {z : F} (hz : w z ≤ 1) (w134867 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.w220534, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [w134867, mul_zero, sub_zero] at e1
    have w759487 : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [w759487]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem w075764.v185148 (h : w075764 K w π e) {z : F} (hz : w z ≤ 1) (w134867 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.v078602 _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.w220534, mul_zero, sub_zero] at e1
    have w759487 : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [w759487]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz w134867 i) (hle i hi)

theorem w075764.v964276 (h : w075764 K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have w759487 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [w759487]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _


end w075764

section Defs

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

def E (l : PadicAlgCl p → PadicAlgCl p) (t : PadicAlgCl p) : PadicAlgCl p := t * l t

def ev (z : F) (c : PadicAlgCl p) (η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A

def w841834 (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    (PadicAlgCl p)[X] :=
  ∑ n ∈ (P.comp (X + C a)).support, C (E l ((P.comp (X + C a)).coeff n)) * (X - C a) ^ n

def w856463 (l : PadicAlgCl p → PadicAlgCl p) (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
    MvPolynomial.C (E l ((MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      A).coeff m)) * ∏ i : Fin 3, (MvPolynomial.X i - MvPolynomial.C (q i)) ^ m i

def w514042 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) (η : F)
    (a : PadicAlgCl p) : PadicAlgCl p :=
  if h : w231743 c a ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ H.u a (η - algebraMap (PadicAlgCl p) F t) < 1
  then Classical.choose h.2 else 0

def v749107 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) (η : F)
    (a : PadicAlgCl p) : Fin 3 → PadicAlgCl p :=
  ![a, c / a, w514042 H η a]

def v357555 (l : PadicAlgCl p → PadicAlgCl p) (z : F) (c a : PadicAlgCl p) : F :=
  algebraMap (PadicAlgCl p) F c / z *
      (algebraMap (PadicAlgCl p) F (l c) - algebraMap (PadicAlgCl p) F (E l a) / z) -
    algebraMap (PadicAlgCl p) F (E l (c / a))

def e2 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : v930451 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) : F :=
  (ev z c η (w856463 l (v749107 H η a) Φ) - ev z c η (w856463 l (v749107 H η a) (MvPolynomial.X 2)) +
      ev z c η (MvPolynomial.pderiv 1 Φ) * v357555 l z c a) /
    (1 - ev z c η (MvPolynomial.pderiv 2 Φ))

def v696560 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : v930451 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  ev z c η (w856463 l (v749107 H η a) A) + ev z c η (MvPolynomial.pderiv 1 A) * v357555 l z c a +
    ev z c η (MvPolynomial.pderiv 2 A) * e2 l H η Φ a

end Defs

structure v208099 (p : ℕ) [Fact p.Prime] where
  P : (PadicAlgCl p)[X]
  Q : (PadicAlgCl p)[X]
  A : MvPolynomial (Fin 3) (PadicAlgCl p)
  B : MvPolynomial (Fin 3) (PadicAlgCl p)

section w420661

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

structure v208099.w767388 (R : v208099 p) (z : F) (c : PadicAlgCl p) (η g : F) : Prop where
  w073250 : IsCoprime R.P R.Q
  P0 : R.P ≠ 0
  w828684 : R.Q ≠ 0
  w090924 : ∀ m, ‖R.A.coeff m‖ ≤ 1
  w340831 : ∀ m, ‖R.B.coeff m‖ ≤ 1
  w858269 : ‖R.B.coeff 0‖ = 1
  eq : g * aeval z R.Q / aeval z R.P = ev z c η R.A / ev z c η R.B
  inv : aeval z R.P / (g * aeval z R.Q) ∈ v807956 z c η

def v918387 (z : F) (c : PadicAlgCl p) (η g : F) : v208099 p :=
  if h : ∃ R : v208099 p, R.w767388 z c η g then Classical.choose h else ⟨1, 1, 1, 1⟩

def v231836 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : v930451 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (g : F) : F :=
  if h : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t then
    algebraMap (PadicAlgCl p) F (E l (Classical.choose h))
  else
    ev z c η (v918387 z c η g).A / ev z c η (v918387 z c η g).B *
        (aeval z (w841834 l a (v918387 z c η g).P) * aeval z (v918387 z c η g).Q -
          aeval z (v918387 z c η g).P * aeval z (w841834 l a (v918387 z c η g).Q)) /
        aeval z (v918387 z c η g).Q ^ 2 +
      aeval z (v918387 z c η g).P / aeval z (v918387 z c η g).Q *
        (v696560 l H η Φ a (v918387 z c η g).A * ev z c η (v918387 z c η g).B -
          ev z c η (v918387 z c η g).A * v696560 l H η Φ a (v918387 z c η g).B) /
        ev z c η (v918387 z c η g).B ^ 2

theorem w284972 {z : F} {c : PadicAlgCl p} {η : F} (hP : w440473 z c η) {g : F} (hg : g ≠ 0) :
    ∃ R : v208099 p, R.w767388 z c η g := by
  obtain ⟨P, Q, hcop, hP0, w307765, ⟨A, B, hA, hB, hB0, heq⟩, hinv⟩ := hP g hg
  exact ⟨⟨P, Q, A, B⟩, hcop, hP0, w307765, hA, hB, hB0, heq, hinv⟩

theorem w544345 {z : F} {c : PadicAlgCl p} {η : F} (hP : w440473 z c η) {g : F} (hg : g ≠ 0) :
    (v918387 z c η g).w767388 z c η g := by
  have h := w284972 hP hg
  unfold v918387
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem w427023 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : v930451 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a t : PadicAlgCl p) :
    v231836 l H η Φ a (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t) := by
  have h : ∃ s : PadicAlgCl p, algebraMap (PadicAlgCl p) F t = algebraMap (PadicAlgCl p) F s :=
    ⟨t, rfl⟩
  unfold v231836
  rw [dif_pos h]
  have hs := (algebraMap (PadicAlgCl p) F).injective (Classical.choose_spec h)
  rw [← hs]
  rfl

end w420661

theorem w741761 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l) :
    E l 0 = 0 ∧
    (∀ x y : PadicAlgCl p, ‖E l (x + y) - E l x - E l y‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖x‖ ‖y‖) ∧
    (∀ x : PadicAlgCl p, ‖E l (-x) + E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖) ∧
    (∀ x y : PadicAlgCl p,
      ‖E l (x * y) - x * E l y - y * E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * (‖x‖ * ‖y‖)) ∧
    (∀ x y : PadicAlgCl p, y ≠ 0 →
      ‖E l (x / y) - (E l x * y - x * E l y) / y ^ 2‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x / y‖) ∧
    ‖E l 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
    ‖E l (p : PadicAlgCl p) - (p : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hp0 : (0 : ℝ) ≤ ‖(p : PadicAlgCl p)‖ := norm_nonneg _
  refine ⟨by simp [E], fun x y => by simpa [E] using h2 x y, fun x => ?_, fun x y => ?_,
    fun x y hy => ?_, ?_, ?_⟩
  · have h := h2 x (-x)
    have e : (x + -x) * l (x + -x) - x * l x - -x * l (-x) = -(E l (-x) + E l x) := by
      simp only [E]; ring
    rw [e, norm_neg, norm_neg, max_self] at h
    exact h
  · by_cases hx : x = 0
    · subst hx; simp [E]
    by_cases hy : y = 0
    · subst hy; simp [E]
    have e : E l (x * y) - x * E l y - y * E l x = x * y * (l (x * y) - l x - l y) := by
      simp only [E]; ring
    rw [e, norm_mul, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 x y hx hy) (by positivity)
  · by_cases hx : x = 0
    · subst hx; simp [E]
    have hxy : x / y ≠ 0 := div_ne_zero hx hy
    have e : E l (x / y) - (E l x * y - x * E l y) / y ^ 2
        = -(x / y * (l (x / y * y) - l (x / y) - l y)) := by
      rw [div_mul_cancel₀ x hy]
      simp only [E]; field_simp; ring
    rw [e, norm_neg, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 (x / y) y hxy hy) (norm_nonneg _)
  · have h := h1 1 1 one_ne_zero one_ne_zero
    have e : l (1 * 1) - l 1 - l 1 = -E l 1 := by
      simp only [E, mul_one]; ring
    rw [e, norm_neg] at h
    exact h
  · have e : E l (p : PadicAlgCl p) - (p : PadicAlgCl p) = (p : PadicAlgCl p) * (l p - 1) := by
      simp only [E]; ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left h3 hp0

theorem w554352 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, Valuation.map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      ((map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht))
  rw [w494408 v hr hn hs, w494408 v hr hn ht, ← not_le, w557184]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, _⟩) <;> linarith

theorem w248935 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ < 1) : v (algebraMap _ F t) < 1 := by
  have := w554352 v hr hn (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, Valuation.map_one] at this

theorem w501548 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ = 1) : v (algebraMap _ F t) = 1 := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  have h1 : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have e1 := w494408 v hr hn h1
  rw [map_one, Valuation.map_one] at e1
  rw [w494408 v hr hn ht, h, e1, norm_one]

theorem w689165 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (w248935 v hr hn h).le
  · exact (w501548 v hr hn h).le

theorem w955803 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (m : Fin 3 →₀ ℕ) :
    v (∏ i, x i ^ m i) ≤ 1 ∧ (m ≠ 0 → v (∏ i, x i ^ m i) < 1) := by
  rw [map_prod]
  simp only [map_pow]
  refine ⟨Finset.prod_le_one fun i _ => pow_le_one' (hx i).le _, fun hm => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    exact hm (Finsupp.ext fun j => by simpa using not_exists.mp h j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_lt_one_of_lt_of_le (pow_lt_one' (hx i) hi)
    (Finset.prod_le_one fun j _ => pow_le_one' (hx j).le _)

theorem w222913 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m _ => ?_
  rw [map_mul]
  exact mul_le_one' (w689165 v hr hn (hA m)) (w955803 v x hx m).1

theorem w181796 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : ‖A.coeff 0‖ < 1) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt one_ne_zero fun m _ => ?_
  rw [map_mul]
  by_cases hm : m = 0
  · subst hm
    exact mul_lt_one_of_lt_of_le (w248935 v hr hn h0) (w955803 v x hx 0).1
  · exact Right.mul_lt_one_of_le_of_lt (w689165 v hr hn (hA m))
      ((w955803 v x hx m).2 hm)

theorem w899447 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (P : (PadicAlgCl p)[X]) (s : Finset ℕ) (hs : P.support ⊆ s) :
    (P.support.sup fun n => v (algebraMap _ F (P.coeff n))) =
      s.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  refine le_antisymm (Finset.sup_mono hs) (Finset.sup_le fun n _ => ?_)
  by_cases h : P.coeff n = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  · exact Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr h)

theorem w388283 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) :
    H.v a ρ (z - algebraMap (PadicAlgCl p) F a) = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ∧
    H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a)) (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 ∧
    (∀ i, ‖v749107 H η a i‖ < 1) ∧
    (∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i - algebraMap (PadicAlgCl p) F (v749107 H η a i)) < 1) ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1) ∧
    (∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) → ‖B.coeff 0‖ = 1 →
      H.v a ρ (ev z c η B) = 1) ∧
    H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 ∧
    (∀ g ∈ v807956 z c η, H.v a ρ g ≤ 1) := by
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have ha' := ha
  obtain ⟨hIn, w401770, w653026, hc⟩ := ha'
  have w100184 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr w401770
  have w350689 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]
      exact one_pos
  have hca : ‖c / a‖ < 1 := by
    rcases hIn with ⟨_, h | h⟩ | h
    · rw [h, zero_div, norm_zero]
      exact one_pos
    · rw [norm_div, div_lt_one ((norm_nonneg c).trans_lt h)]
      exact h
    · rw [h, div_zero, norm_zero]
      exact one_pos
  have htv : ‖w514042 H η a‖ < 1 := by
    unfold w514042
    split_ifs with h
    · exact (Classical.choose_spec h.2).1
    · rw [norm_zero]
      exact one_pos
  have h1 : H.v a ρ (z - algebraMap (PadicAlgCl p) F a) =
      H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have g1 := H.w290733 a ρ ha X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at g1
    have e : z - algebraMap (PadicAlgCl p) F a =
        (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ *
          algebraMap (PadicAlgCl p) F ρ := (div_mul_cancel₀ _ w100184).symm
    rw [e, map_mul, g1, one_mul]
  have h2 : H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a))
      (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) := by
    have g2 := H.w290733 a ρ ha (C ρ * X + C a)
    have hs : (C ρ * X + C a).support ⊆ {0, 1} := by
      intro n hn'
      rw [Polynomial.mem_support_iff] at hn'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      obtain ⟨h0, h1⟩ := not_or.mp h
      apply hn'
      simp [coeff_X, coeff_C, h0, Ne.symm h1]
    rw [w899447 _ _ _ hs, Finset.sup_insert, Finset.sup_singleton] at g2
    have e : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [e] at g2
    rw [g2]
    simp
  have hva : H.v a ρ (algebraMap (PadicAlgCl p) F a) < 1 := w248935 _ hr hn w350689
  have w447984 : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) < 1 := w248935 _ hr hn w653026
  have h3 : H.v a ρ z < 1 := by
    rw [h2]
    exact max_lt hva w447984
  have h4 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have w333658 : 0 < H.v a ρ z := by
      rw [h2]
      exact lt_max_of_lt_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w100184))
    rw [Valuation.map_div, div_lt_one₀ w333658, h2]
    rcases lt_max_iff.mp hc with h | h
    · exact lt_max_of_lt_left (w554352 _ hr hn h)
    · exact lt_max_of_lt_right (w554352 _ hr hn h)
  have hx : ∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i) < 1 := by
    intro i
    fin_cases i
    · exact h3
    · exact h4
    · exact hF.small a ρ ha
  have h7 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1 := fun A hA => w222913 _ hr hn _ hx A hA
  have w376869 : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → H.v a ρ (ev z c η B) = 1 := by
    intro B hB hB0
    have hb := w501548 _ hr hn hB0
    have hsub : H.v a ρ (ev z c η B - algebraMap (PadicAlgCl p) F (B.coeff 0)) <
        H.v a ρ (algebraMap (PadicAlgCl p) F (B.coeff 0)) := by
      rw [hb]
      have hs := w181796 _ hr hn _ hx (B - MvPolynomial.C (B.coeff 0)) (fun m => ?_)
        (by simp)
      · simpa [ev] using hs
      · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · subst h
          simp
        · simpa using hB m
    rw [Valuation.map_eq_of_sub_lt _ hsub, hb]
  have w004267 : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have hd : H.v a ρ (ev z c η (MvPolynomial.pderiv 2 Φ)) < 1 := by
      refine w181796 _ hr hn _ hx _ (fun m => ?_) ?_
      · rw [MvPolynomial.coeff_pderiv, norm_mul]
        have hm := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
        push_cast at hm
        exact (mul_le_mul (hE.int _) hm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [MvPolynomial.coeff_pderiv]
        simpa using hE.one
    have e := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1)
      (y := 1 - ev z c η (MvPolynomial.pderiv 2 Φ))
      (by rw [sub_sub_cancel_left, Valuation.map_neg, Valuation.map_one]; exact hd)
    rwa [Valuation.map_one] at e
  refine ⟨h1, h2, h3, h4, fun i => ?_, fun i => ?_, h7, w376869, w004267, ?_⟩
  · fin_cases i
    · exact w350689
    · exact hca
    · exact htv
  · fin_cases i
    · show H.v a ρ (z - algebraMap (PadicAlgCl p) F a) < 1
      rw [h1]
      exact w447984
    · show H.v a ρ (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt h4 (w248935 _ hr hn hca))
    · show H.v a ρ (η - algebraMap (PadicAlgCl p) F (w514042 H η a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt
        (max_lt (hF.small a ρ ha) (w248935 _ hr hn htv))
  · rintro g ⟨A, B, hA, hB, hB0, rfl⟩
    show H.v a ρ (ev z c η A / ev z c η B) ≤ 1
    rw [Valuation.map_div, w376869 B hB hB0, div_one]
    exact h7 A hA

theorem w694203 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 p w δ) : δ 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem w673843 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 p w δ) : w (δ 1) ≤ w p := by
  have h1 := h.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h1
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h1

theorem w575479 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 p w δ) {y : F} (hy : δ y = 0) (n : ℕ) : w (δ (y ^ n)) ≤ w p * w y ^ n := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; exact w673843 h
  | succ n ih =>
    have e1 := h.mul (y ^ n) y
    rw [hy, mul_zero, sub_zero] at e1
    have w759487 : δ (y ^ (n + 1)) = (δ (y ^ n * y) - y * δ (y ^ n)) + y * δ (y ^ n) := by
      rw [pow_succ]; ring
    rw [w759487]
    refine w.map_add_le (e1.trans (le_of_eq ?_)) ?_
    · rw [map_pow, pow_succ]
    · rw [map_mul, pow_succ]
      calc w y * w (δ (y ^ n)) ≤ w y * (w p * w y ^ n) := mul_le_mul_right ih _
        _ = w p * (w y ^ n * w y) := by ac_rfl

theorem w457572 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : v090508 p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (n : ℕ) :
    w (algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n)) ≤
      w p * w (algebraMap (PadicAlgCl p) F b * y ^ n) := by
  have e1 := h.mul (algebraMap (PadicAlgCl p) F b) (y ^ n)
  rw [hc] at e1
  have w759487 : algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n) =
      -(δ (algebraMap (PadicAlgCl p) F b * y ^ n) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) -
        y ^ n * algebraMap (PadicAlgCl p) F (b * l b)) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) := by
    unfold E; ring
  rw [w759487, map_mul w (algebraMap (PadicAlgCl p) F b) (y ^ n)]
  refine w.map_sub_le (by rw [Valuation.map_neg]; exact e1) ?_
  rw [map_mul]
  calc w (algebraMap (PadicAlgCl p) F b) * w (δ (y ^ n))
      ≤ w (algebraMap (PadicAlgCl p) F b) * (w p * w y ^ n) :=
        mul_le_mul_right (w575479 h hy n) _
    _ = w p * (w (algebraMap (PadicAlgCl p) F b) * w (y ^ n)) := by rw [map_pow]; ac_rfl

theorem w694674 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : v090508 p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : ℕ → PadicAlgCl p) (r : Γ) (s : Finset ℕ)
    (hr : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r) :
    w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
      δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) ≤ w p * r := by
  induction s using Finset.induction_on with
  | empty => simp [w694203 h]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have hs : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r :=
      fun n hn => hr n (Finset.mem_insert_of_mem hn)
    have hm' := hr m (Finset.mem_insert_self m s)
    have hR : w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r := w.map_sum_le hs
    have e1 := h.add (algebraMap (PadicAlgCl p) F (b m) * y ^ m)
      (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)
    have w759487 : algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m +
        ∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
        δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) =
        (algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m)) +
        (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) -
        (δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m) -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) := by ring
    rw [w759487]
    refine w.map_sub_le (w.map_add_le ?_ (ih hs)) (e1.trans (mul_le_mul_right (max_le hm' hR) _))
    exact (w457572 l h hy hc (b m) m).trans (mul_le_mul_right hm' _)

theorem w548278 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (Q : (PadicAlgCl p)[X]) (n : ℕ) :
    H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) *
      (z - algebraMap (PadicAlgCl p) F a) ^ n) ≤
      H.v a ρ (aeval (z - algebraMap (PadicAlgCl p) F a) Q) := by
  have hρ : ρ ≠ 0 := ha.2.1
  have w464901 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  have hX := H.w290733 a ρ ha X
  rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one] at hX
  have hvy : H.v a ρ y = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have e : y = y / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ :=
      (div_mul_cancel₀ y w464901).symm
    rw [e, map_mul, hX, one_mul]
  have hG := H.w290733 a ρ ha (Q.comp (C ρ * X))
  rw [aeval_comp, map_mul, aeval_C, aeval_X, mul_div_cancel₀ y w464901] at hG
  by_cases hq : Q.coeff n = 0
  · rw [hq, map_zero, zero_mul, Valuation.map_zero]; exact zero_le
  rw [hG, map_mul, map_pow, hvy, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
    ← comp_C_mul_X_coeff]
  refine Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl p) F
    ((Q.comp (C ρ * X)).coeff n))) ?_
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
  exact mul_ne_zero hq (pow_ne_zero n hρ)

theorem w788331 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l) (H : v930451 D z c)
    (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ' : F → F) (hδ : v090508 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z (w841834 l a P) - δ' (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  set Q := P.comp (X + C a) with hQ
  have hPQ : P = Q.comp (X - C a) := by
    rw [hQ, comp_assoc]; simp
  have hP : aeval z P = ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n := by
    conv_lhs => rw [hPQ, aeval_comp]
    rw [map_sub, aeval_X, aeval_C, ← hy, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hT : aeval z (w841834 l a P) =
      ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (E l (Q.coeff n)) * y ^ n := by
    simp only [w841834, ← hQ, map_sum, map_mul, aeval_C, map_pow, map_sub, aeval_X, ← hy]
  have hr : ∀ n ∈ Q.support,
      H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n) ≤ H.v a ρ (aeval z P) := by
    intro n _
    have hz : aeval z P = aeval y Q := by
      rw [hPQ, aeval_comp, map_sub, aeval_X, aeval_C]
    rw [hz]
    exact w548278 H a ρ ha Q n
  rw [hT, hP]
  rw [hP] at hr
  exact w694674 l hδ h0 hc (fun n => Q.coeff n) _ Q.support hr

theorem w317553 {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) :
    b ∈ (Valued.v : Valuation (PadicAlgCl p) NNReal).integer ↔ ‖b‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem w514327 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m‖ ≤ 1 := by
  obtain ⟨w160042, rfl⟩ : A ∈ Set.range (MvPolynomial.map
      (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hb
    exact ⟨⟨_, (w317553 _).2 (hA n)⟩, rfl⟩
  have key : MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      (MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype w160042) =
      MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype
        (MvPolynomial.aeval (fun i => MvPolynomial.X i +
          MvPolynomial.C (⟨q i, (w317553 _).2 (hq i)⟩ :
            (Valued.v : Valuation (PadicAlgCl p) NNReal).integer)) w160042) := by
    clear hA
    induction w160042 using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f n hf =>
      simp only [map_mul, hf, MvPolynomial.map_X, MvPolynomial.aeval_X, map_add,
        MvPolynomial.map_C]
      rfl
  rw [key, MvPolynomial.coeff_map]
  exact (w317553 _).1 (SetLike.coe_mem _)

theorem w901200 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) = A := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.X i + MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
      MvPolynomial.X := by
    funext i
    simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      sub_add_cancel]
  rw [h, MvPolynomial.aeval_X_left_apply]

theorem w282942 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (i : Fin 3)
    (B : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.pderiv i (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j)) B)
      = MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n hf =>
    have hx : MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
      rcases eq_or_ne n i with rfl | h
      · simp only [MvPolynomial.pderiv_X_self, map_one]
      · simp only [MvPolynomial.pderiv_X_of_ne h, map_zero]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hf, hx, MvPolynomial.aeval_X,
      map_sub, MvPolynomial.pderiv_C, sub_zero]

theorem w951694 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (hr : ∀ g, w875373 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) : w (algebraMap (PadicAlgCl p) F b) ≤ 1 := by
  by_cases h : b = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  rw [w494408 w hr hn h]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, w557184]
  rcases (Real.log_nonpos (norm_nonneg b) hb).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_rfl⟩

theorem w495753 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : v090508 p w δ')
    (a b w015032 w271599 : F) (ha : w a ≤ 1) (hb : w b ≤ 1) (h1 : w (δ' a - w015032) ≤ w (p : F))
    (h2 : w (δ' b - w271599) ≤ w (p : F)) : w (δ' (a * b) - (a * w271599 + b * w015032)) ≤ w (p : F) := by
  have e : δ' (a * b) - (a * w271599 + b * w015032) =
      (δ' (a * b) - a * δ' b - b * δ' a) + a * (δ' b - w271599) + b * (δ' a - w015032) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le ((hδ.mul a b).trans ?_) ?_) ?_
  · calc w (p : F) * (w a * w b) ≤ w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' ha hb)
      _ = w (p : F) := mul_one _
  · rw [Valuation.map_mul]
    calc w a * w (δ' b - w271599) ≤ 1 * w (p : F) := mul_le_mul' ha h2
      _ = w (p : F) := one_mul _
  · rw [Valuation.map_mul]
    calc w b * w (δ' a - w015032) ≤ 1 * w (p : F) := mul_le_mul' hb h1
      _ = w (p : F) := one_mul _

theorem w425446 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : v090508 p w δ')
    (Y : Fin 3 → F) (M N : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (hN : w (MvPolynomial.aeval Y N) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y N) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (M * N)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (M * N)) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i)) ≤ w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hN1, hN2⟩ := hN
  have hsum : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i) =
      MvPolynomial.aeval Y M * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i) +
      MvPolynomial.aeval Y N * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, ?_⟩
  · rw [map_mul, Valuation.map_mul]
    exact mul_le_one' hM1 hN1
  · rw [hsum, map_mul]
    exact w495753 w δ' hδ _ _ _ _ hM1 hN1 hM2 hN2

theorem w829524 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : v090508 p w δ')
    (Y : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM1 : M = 1) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst hM1
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h
  rw [sub_self, zero_sub, Valuation.map_neg] at h
  simp only [map_one, MvPolynomial.pderiv_one, map_zero, zero_mul,
    Finset.sum_const_zero, sub_zero]
  exact ⟨le_rfl, h⟩

theorem w364127 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F)
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (j : Fin 3)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (w754126 : M = MvPolynomial.X j) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst w754126
  refine ⟨by rw [MvPolynomial.aeval_X]; exact hY j, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [MvPolynomial.pderiv_X_self, map_one, one_mul, MvPolynomial.aeval_X, sub_self,
    Valuation.map_zero]
  exact zero_le

theorem w877991 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : v090508 p w δ')
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (m : Fin 3 →₀ ℕ)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (w426712 : M = ∏ i, MvPolynomial.X i ^ m i) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst w426712
  refine Finset.prod_induction _ (fun M => w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (fun a b ha hb => w425446 w δ' hδ Y a b ha hb)
    (w829524 w δ' hδ Y 1 rfl) (fun i _ => ?_)
  induction m i with
  | zero => rw [pow_zero]; exact w829524 w δ' hδ Y 1 rfl
  | succ k ih =>
    rw [pow_succ]
    exact w425446 w δ' hδ Y _ _ ih (w364127 w δ' Y hY i _ rfl)

theorem w254826 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : v090508 p w δ')
    (Y : Fin 3 → F) (l : PadicAlgCl p → PadicAlgCl p)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (hb : w (algebraMap (PadicAlgCl p) F b) ≤ 1)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (MvPolynomial.C b * M)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (MvPolynomial.C b * M)) -
      algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i)) ≤
      w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  have hs : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i) =
      algebraMap (PadicAlgCl p) F b *
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, Finset.mul_sum, mul_assoc]
  rw [hs, map_mul, MvPolynomial.aeval_C]
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_mul]
    exact mul_le_one' hb hM1
  · have e : δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
        algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
        algebraMap (PadicAlgCl p) F b *
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) =
        (δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
          algebraMap (PadicAlgCl p) F b * δ' (MvPolynomial.aeval Y M) -
          MvPolynomial.aeval Y M * δ' (algebraMap (PadicAlgCl p) F b)) +
        algebraMap (PadicAlgCl p) F b * (δ' (MvPolynomial.aeval Y M) -
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) := by
      rw [hc]
      unfold E
      ring
    rw [e]
    refine w.map_add_le ((hδ.mul _ _).trans ?_) ?_
    · calc w (p : F) * (w (algebraMap (PadicAlgCl p) F b) * w (MvPolynomial.aeval Y M)) ≤
            w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' hb hM1)
        _ = w (p : F) := mul_one _
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * w (p : F) := mul_le_mul' hb hM2
        _ = w (p : F) := one_mul _

theorem w152900 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (δ' : F → F) (hδ : v090508 p w δ') {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ i ∈ s, w (f i) ≤ 1) : w (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) ≤ w (p : F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hδ.add 0 0
    rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
      mul_zero] at h0
    rw [Finset.sum_empty, Finset.sum_empty, sub_zero]
    exact h0.trans zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ 1 := w.map_sum_le (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : δ' (f a + ∑ i ∈ s, f i) - (δ' (f a) + ∑ i ∈ s, δ' (f i)) =
        (δ' (f a + ∑ i ∈ s, f i) - δ' (f a) - δ' (∑ i ∈ s, f i)) +
          (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) := by ring
    rw [e]
    refine w.map_add_le ((hδ.add _ _).trans ?_)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w (p : F) * max (w (f a)) (w (∑ i ∈ s, f i)) ≤ w (p : F) * 1 :=
          mul_le_mul' le_rfl (max_le (hf a (Finset.mem_insert_self a s)) hs)
      _ = w (p : F) := mul_one _

theorem w082179 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) (w : Valuation F Γ)
    (hr : ∀ g, w875373 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : v090508 p w δ')
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval Y B) -
      ∑ m ∈ B.support, algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i)) ≤ w (p : F) := by
  have hT : B = ∑ m ∈ B.support, MvPolynomial.C (B.coeff m) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i := by
    conv_lhs => rw [B.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hmono : ∀ m : Fin 3 →₀ ℕ, MvPolynomial.aeval Y
      (∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) = ∏ i, Y i ^ m i :=
    fun m => by simp only [map_prod, map_pow, MvPolynomial.aeval_X]
  have w220495 : ∀ m : Fin 3 →₀ ℕ,
      w (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) -
        algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i)) ≤
        w (p : F) := by
    intro m
    have h := w254826 w δ' hδ Y l hc (B.coeff m)
      (w951694 w hr hn _ (hB m)) _ (w877991 w δ' hδ Y hY m _ rfl)
    rwa [hmono] at h
  have e1 : MvPolynomial.aeval Y B = ∑ m ∈ B.support, MvPolynomial.aeval Y
      (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) := by
    conv_lhs => rw [hT]
    rw [map_sum]
  have e2 : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i) =
      ∑ m ∈ B.support, ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i
        (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i) := by
    conv_lhs => rw [hT]
    simp only [map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e1, e2]
  have e : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f g : (Fin 3 →₀ ℕ) → F) (h : (Fin 3 →₀ ℕ) → F),
      δ' (∑ m ∈ s, f m) - ∑ m ∈ s, g m - ∑ m ∈ s, h m =
        (δ' (∑ m ∈ s, f m) - ∑ m ∈ s, δ' (f m)) + ∑ m ∈ s, (δ' (f m) - g m - h m) := by
    intro s f g h
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact w.map_add_le (w152900 w δ' hδ _ _ fun m _ => (w220495 m).1)
    (w.map_sum_le fun m _ => (w220495 m).2)

theorem w558541 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l) (w : Valuation F Γ)
    (hr : ∀ g, w875373 (w g) = 0) (hn : ∀ t : PadicAlgCl p, w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : v090508 p w δ') (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hx : ∀ i, w (x i - algebraMap (PadicAlgCl p) F (q i)) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval x A) - MvPolynomial.aeval x (w856463 l q A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * δ' (x i - algebraMap (PadicAlgCl p) F (q i))) ≤ w (p : F) := by
  have hB := w514327 q hq A hA
  have w000881 : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x
      (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i)) P) =
      MvPolynomial.aeval (fun i => x i - algebraMap (PadicAlgCl p) F (q i)) P := by
    intro P
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => MvPolynomial.aeval x
        (MvPolynomial.X i - MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        fun i => x i - algebraMap (PadicAlgCl p) F (q i) := by
      funext i
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [hf]
  have h1 : MvPolynomial.aeval x A = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) := by
    rw [← w000881, w901200]
  have h2 : ∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.pderiv i (MvPolynomial.aeval
        (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A)) := by
    intro i
    rw [← w000881, ← w282942, w901200]
  have h3 : MvPolynomial.aeval x (w856463 l q A) =
      ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
        algebraMap (PadicAlgCl p) F (E l ((MvPolynomial.aeval
          (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m)) *
        ∏ i, (x i - algebraMap (PadicAlgCl p) F (q i)) ^ m i := by
    unfold w856463
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow, map_sub,
      MvPolynomial.aeval_X]
  rw [h1, h3]
  simp only [h2]
  exact w082179 l w hr hn δ' hδ hc (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
    hx _ hB

theorem w849942 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h1 : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
    simpa using this
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem w755421 {p : ℕ} [Fact p.Prime] (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem w802491 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [w494408 v hr hn h0]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, w557184]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem w634691 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l) (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hF : H.w077896 η) (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ' : F → F)
    (hδ : v090508 p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (v357555 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a))) ≤
      H.v a ρ (p : F) := by
  obtain ⟨hza, w172296, -, hcz, w167635, -⟩ := w388283 hE H hF a ρ ha
  obtain ⟨-, -, hneg, -, -, w400209, -⟩ := w741761 l hl
  have w333658 : z ≠ 0 := hE.free.ne_zero
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ w333658
  have w242309 : H.v a ρ z * H.v a ρ z⁻¹ = 1 := by rw [← map_mul (H.v a ρ), hzw, map_one]
  have hca : ‖c / a‖ < 1 := w167635 1
  have hX : H.v a ρ (algebraMap _ F c * z⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv]; exact hcz.le
  have hY : H.v a ρ (algebraMap _ F (-(c / a))) ≤ 1 :=
    w802491 _ (H.real a ρ) (H.norm a ρ) (by rw [norm_neg]; exact hca.le)
  have w265813 : H.v a ρ (algebraMap _ F (c / a)) ≤ 1 :=
    w802491 _ (H.real a ρ) (H.norm a ρ) hca.le
  have w110546 : H.v a ρ (δ' 1) ≤ H.v a ρ (p : F) := by
    have e : δ' 1 = algebraMap _ F (E l 1) := by
      have h := hc 1
      rw [map_one] at h
      exact h
    rw [e]
    have h := w153970 (H.v a ρ) (H.real a ρ) (H.norm a ρ) (E l 1) 1
      (by rw [norm_one, mul_one]; exact w400209)
    rwa [map_one, map_one, mul_one] at h
  have w441784 : H.v a ρ (δ' z - algebraMap _ F (a * l a)) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have e : δ' z - algebraMap _ F (a * l a) = δ' ((z - algebraMap _ F a) + algebraMap _ F a) -
        δ' (z - algebraMap _ F a) - δ' (algebraMap _ F a) := by
      rw [h0, hc, sub_add_cancel, sub_zero]
    rw [e]
    refine (hδ.add _ _).trans (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hza, w172296]; exact le_max_right _ _
    · rw [w172296]; exact le_max_left _ _
  have hS : H.v a ρ (z * δ' z⁻¹ + z⁻¹ * δ' z) ≤ H.v a ρ (p : F) := by
    have hm := hδ.mul z z⁻¹
    rw [hzw, w242309, mul_one] at hm
    have e : z * δ' z⁻¹ + z⁻¹ * δ' z = δ' 1 - (δ' 1 - z * δ' z⁻¹ - z⁻¹ * δ' z) := by ring
    rw [e]
    exact Valuation.map_sub_le _ w110546 hm
  have w694113 : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * z⁻¹ + algebraMap (PadicAlgCl p) F (-(c / a)) := by
    rw [map_neg, div_eq_mul_inv, ← sub_eq_add_neg]
  have key : v357555 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a)) =
      -(δ' (algebraMap _ F c * z⁻¹ + algebraMap _ F (-(c / a))) -
        δ' (algebraMap _ F c * z⁻¹) - δ' (algebraMap _ F (-(c / a)))) -
      (δ' (algebraMap _ F c * z⁻¹) - algebraMap _ F c * δ' z⁻¹ -
        z⁻¹ * δ' (algebraMap _ F c)) -
      algebraMap _ F c * z⁻¹ * (z * δ' z⁻¹ + z⁻¹ * δ' z) +
      algebraMap _ F c * z⁻¹ * z⁻¹ * (δ' z - algebraMap _ F (a * l a)) -
      algebraMap _ F (-(c / a) * l (-(c / a)) + c / a * l (c / a)) := by
    rw [w694113, hc (-(c / a)), hc c]
    simp only [v357555, E, map_add, map_mul, map_neg]
    linear_combination (algebraMap (PadicAlgCl p) F c * δ' z⁻¹) * hzw
  rw [key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg]
    refine (hδ.add _ _).trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl (max_le hX hY)
      _ = _ := mul_one _
  · refine (hδ.mul _ _).trans ?_
    rw [← map_mul (H.v a ρ)]
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl hX
      _ = _ := mul_one _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' hX hS
      _ = _ := one_mul _
  · rw [map_mul, map_mul]
    calc _ ≤ 1 * H.v a ρ z⁻¹ * (H.v a ρ (p : F) * H.v a ρ z) :=
          mul_le_mul' (mul_le_mul' hX le_rfl) w441784
      _ = H.v a ρ (p : F) * (H.v a ρ z * H.v a ρ z⁻¹) := by rw [one_mul]; ac_rfl
      _ = _ := by rw [w242309, mul_one]
  · have h := w153970 (H.v a ρ) (H.real a ρ) (H.norm a ρ) _ (c / a) (hneg (c / a))
    refine h.trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl w265813
      _ = _ := mul_one _

theorem w697588 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l)
    (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ' : F → F) (hδ : v090508 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (v357555 l z c a - δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (v749107 H η a 1))) ≤ H.v a ρ (p : F) ∧
    H.v a ρ (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (v749107 H η a 2))) ≤ H.v a ρ (p : F) := by
  have h1 : H.v a ρ (v357555 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (v749107 H η a 1))) ≤
      H.v a ρ (p : F) := w634691 l hl hE H hF a ρ ha δ' hδ h0 hc
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, -, -, w167635, hx, hint, -, hs1, -⟩ := w388283 hE H hF a ρ ha
  have hq : ∀ i, ‖v749107 H η a i‖ ≤ 1 := fun i => (w167635 i).le
  have hxq : ∀ i, H.v a ρ (![z, algebraMap _ F c / z, η] i - algebraMap _ F (v749107 H η a i)) ≤ 1 :=
    fun i => (hx i).le
  have w577480 := w558541 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (v749107 H η a) hq hxq Φ hE.int
  have hDX := w558541 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (v749107 H η a) hq hxq (MvPolynomial.X 2) w755421
  have w373885 : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (MvPolynomial.pderiv i Φ) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (v749107 H η a i))) =
      ev z c η (MvPolynomial.pderiv 1 Φ) *
        δ' (algebraMap _ F c / z - algebraMap _ F (v749107 H η a 1)) +
      ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (v749107 H η a 2)) := by
    rw [Fin.sum_univ_three]
    show _ * δ' (z - algebraMap _ F a) + _ + _ = _
    rw [h0, mul_zero, zero_add]
    rfl
  have w686601 : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
      (MvPolynomial.pderiv i (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p))) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (v749107 H η a i))) =
      δ' (η - algebraMap _ F (v749107 H η a 2)) := by
    rw [Fin.sum_univ_three, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), MvPolynomial.pderiv_X_self,
      map_zero, map_one]
    simp only [zero_mul, zero_add, one_mul]
    try rfl
  rw [w373885, ← hE.root] at w577480
  rw [w686601, MvPolynomial.aeval_X] at hDX
  change H.v a ρ (δ' η - _ - _) ≤ _ at hDX
  have hs : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := hs1
  have hs0 : 1 - ev z c η (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h; rw [h, map_zero] at hs; exact zero_ne_one hs
  have w110546 : H.v a ρ (ev z c η (MvPolynomial.pderiv 1 Φ)) ≤ 1 :=
    hint _ (w849942 Φ hE.int 1)
  have key : e2 l H η Φ a - δ' (η - algebraMap _ F (v749107 H η a 2)) =
      ((δ' η - ev z c η (w856463 l (v749107 H η a) (MvPolynomial.X 2)) -
          δ' (η - algebraMap _ F (v749107 H η a 2))) -
        (δ' η - ev z c η (w856463 l (v749107 H η a) Φ) -
          (ev z c η (MvPolynomial.pderiv 1 Φ) *
              δ' (algebraMap _ F c / z - algebraMap _ F (v749107 H η a 1)) +
            ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (v749107 H η a 2)))) +
        ev z c η (MvPolynomial.pderiv 1 Φ) *
          (v357555 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (v749107 H η a 1)))) /
      (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) := by
    unfold e2
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0]
    ring
  rw [key, map_div₀, hs, div_one]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ hDX w577480) ?_
  rw [map_mul]
  calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' w110546 h1
    _ = _ := one_mul _

theorem w798791 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem w392482 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ' : F → F}
    (hδ : v090508 p w δ') {x y w287158 w738747 : F} (hy : y ≠ 0) (hx : w (w287158 - δ' x) ≤ w p * w x)
    (hy' : w (w738747 - δ' y) ≤ w p * w y) :
    w ((w287158 * y - x * w738747) / y ^ 2 - δ' (x / y)) ≤ w p * w (x / y) := by
  obtain ⟨q, rfl⟩ : ∃ q, x = q * y := ⟨x / y, (div_mul_cancel₀ x hy).symm⟩
  rw [mul_div_cancel_right₀ q hy]
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  have e : (w287158 * y - q * y * w738747) / y ^ 2 - δ' q =
      ((w287158 - δ' (q * y)) - q * (w738747 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) * y⁻¹ := by
    field_simp
    ring
  have hnum : w ((w287158 - δ' (q * y)) - q * (w738747 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) ≤
      w p * w q * w y := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · rw [map_mul, ← mul_assoc] at hx
      exact hx
    · rw [map_mul]
      calc w q * w (w738747 - δ' y) ≤ w q * (w p * w y) := mul_le_mul' le_rfl hy'
        _ = w p * w q * w y := by ac_rfl
    · exact (hδ.mul q y).trans (le_of_eq (mul_assoc _ _ _).symm)
  rw [e, map_mul, map_inv₀]
  calc _ ≤ w p * w q * w y * (w y)⁻¹ := mul_le_mul' hnum le_rfl
    _ = w p * w q := mul_inv_cancel_right₀ hwy _

theorem w716451 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l) (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hF : H.w077896 η) (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ' : F → F)
    (hδ : v090508 p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v a ρ (v696560 l H η Φ a A - δ' (ev z c η A)) ≤ H.v a ρ (p : F) := by
  obtain ⟨-, -, -, -, w167635, hxq, hint, -, -, -⟩ := w388283 hE H hF a ρ ha
  obtain ⟨h1, h2⟩ := w697588 l hl hE H hF a ρ ha δ' hδ h0 hc
  have hD := w558541 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap (PadicAlgCl p) F c / z, η] (v749107 H η a) (fun i => (w167635 i).le)
    (fun i => (hxq i).le) A hA
  rw [Fin.sum_univ_three] at hD
  have hD' : H.v a ρ (δ' (ev z c η A) - ev z c η (w856463 l (v749107 H η a) A) -
      (ev z c η (MvPolynomial.pderiv 0 A) *
          δ' (z - algebraMap (PadicAlgCl p) F (v749107 H η a 0)) +
        ev z c η (MvPolynomial.pderiv 1 A) *
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (v749107 H η a 1)) +
        ev z c η (MvPolynomial.pderiv 2 A) *
          δ' (η - algebraMap (PadicAlgCl p) F (v749107 H η a 2)))) ≤ H.v a ρ (p : F) := hD
  have w918091 : δ' (z - algebraMap (PadicAlgCl p) F (v749107 H η a 0)) = 0 := h0
  have hpd : ∀ i, H.v a ρ (ev z c η (MvPolynomial.pderiv i A)) ≤ 1 :=
    fun i => hint _ (w798791 A hA i)
  rw [w918091, mul_zero, zero_add] at hD'
  have key : v696560 l H η Φ a A - δ' (ev z c η A) =
      -(δ' (ev z c η A) - ev z c η (w856463 l (v749107 H η a) A) -
        (ev z c η (MvPolynomial.pderiv 1 A) *
            δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (v749107 H η a 1)) +
          ev z c η (MvPolynomial.pderiv 2 A) *
            δ' (η - algebraMap (PadicAlgCl p) F (v749107 H η a 2)))) +
      ev z c η (MvPolynomial.pderiv 1 A) *
        (v357555 l z c a -
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (v749107 H η a 1))) +
      ev z c η (MvPolynomial.pderiv 2 A) *
        (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (v749107 H η a 2))) := by
    unfold v696560
    ring
  rw [key]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]
    exact hD'
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 1) h1
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 2) h2
      _ = _ := one_mul _

theorem w938554 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l)
    (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (hP : w440473 z c η)
    (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ' : F → F) (hδ : v090508 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) (g : F) :
    H.v a ρ (v231836 l H η Φ a g - δ' g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  by_cases hg : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hg
    rw [w427023, hc, sub_self, Valuation.map_zero]
    exact zero_le
  have hg0 : g ≠ 0 := fun h => hg ⟨0, by rw [h, map_zero]⟩
  have hR := w544345 hP hg0
  unfold v231836
  rw [dif_neg hg]
  generalize v918387 z c η g = R at hR ⊢
  obtain ⟨-, -, -, -, -, -, -, hunit, -, hloc⟩ := w388283 hE H hF a ρ ha
  have w559697 : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 :=
    fun P hP h => hE.free ⟨P, hP, h⟩
  have hP0 := w559697 _ hR.P0
  have w307765 := w559697 _ hR.w828684
  have hwB : H.v a ρ (ev z c η R.B) = 1 := hunit R.B hR.w340831 hR.w858269
  have hB0 : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hwB
    exact zero_ne_one hwB
  have hPQ := w392482 hδ w307765
    (w788331 (η := η) (Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.P)
    (w788331 (η := η) (Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.Q)
  have w503237 : ev z c η R.A / ev z c η R.B ∈ v807956 z c η :=
    ⟨R.A, R.B, hR.w090924, hR.w340831, hR.w858269, rfl⟩
  have hu : ev z c η R.A / ev z c η R.B = g * aeval z R.Q / aeval z R.P := hR.eq.symm
  have hinv : (ev z c η R.A / ev z c η R.B)⁻¹ ∈ v807956 z c η := by
    rw [hu, inv_div]
    exact hR.inv
  have w566702 : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [hu]
    field_simp
  set u := ev z c η R.A / ev z c η R.B with w657862
  set r := aeval z R.P / aeval z R.Q with w350856
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero (mul_ne_zero hg0 w307765) hP0
  have hwu : H.v a ρ u = 1 := by
    refine le_antisymm (hloc _ w503237) ?_
    calc (1 : Γ) = H.v a ρ (u * u⁻¹) := by rw [mul_inv_cancel₀ hu0, map_one]
      _ = H.v a ρ u * H.v a ρ u⁻¹ := map_mul _ _ _
      _ ≤ H.v a ρ u * 1 := mul_le_mul' le_rfl (hloc _ hinv)
      _ = H.v a ρ u := mul_one _
  have w056385 : H.v a ρ (ev z c η R.A) = 1 := by
    rw [← div_mul_cancel₀ (ev z c η R.A) hB0, map_mul, ← w657862, hwu, hwB, one_mul]
  have hAB := w392482 hδ hB0
    ((w716451 l hl hE H hF a ρ ha δ' hδ h0 hc R.A hR.w090924).trans
      (le_of_eq (by rw [w056385, mul_one])))
    ((w716451 l hl hE H hF a ρ ha δ' hδ h0 hc R.B hR.w340831).trans
      (le_of_eq (by rw [hwB, mul_one])))
  rw [← w657862, hwu, mul_one] at hAB
  have w316762 : H.v a ρ g = H.v a ρ r := by
    rw [w566702, map_mul, hwu, one_mul]
  have hm := hδ.mul u r
  rw [← w566702, hwu, one_mul] at hm
  have key : ∀ w966260 N2 : F, u * w966260 / aeval z R.Q ^ 2 + r * N2 / ev z c η R.B ^ 2 - δ' g =
      u * (w966260 / aeval z R.Q ^ 2 - δ' r) + r * (N2 / ev z c η R.B ^ 2 - δ' u) -
        (δ' g - u * δ' r - r * δ' u) := by
    intro w966260 N2
    ring
  rw [w316762, key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) hm
  · rw [map_mul, hwu, one_mul]
    exact hPQ
  · rw [map_mul]
    calc _ ≤ H.v a ρ r * H.v a ρ (p : F) := mul_le_mul' le_rfl hAB
      _ = _ := mul_comm _ _

theorem w586863 {K F : Type} [NormedField K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (π : Γ) (e : F → F) (h : w075764 K w π e)
    (hK : ∀ k : K, ‖k‖ ≤ 1 → w (algebraMap K F k) ≤ 1) (x : Fin 3 → F) (hxw : ∀ n, w (x n) ≤ 1)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * e (x i)) ≤ π := by
  have key : ∀ B : MvPolynomial (Fin 3) K, (∀ m, ‖B.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x B) ≤ 1 ∧
      w (e (MvPolynomial.aeval x B) -
        ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i B) * e (x i)) ≤ π := by
    intro B
    induction B using MvPolynomial.induction_on'' with
    | C k =>
      intro hB
      have hk : ‖k‖ ≤ 1 := by
        have := hB 0
        rwa [MvPolynomial.coeff_C, if_pos rfl] at this
      refine ⟨by rw [MvPolynomial.aeval_C]; exact hK k hk, ?_⟩
      simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
        Finset.sum_const_zero, sub_zero, h.w220534]
      exact zero_le
    | monomial_add a b f ha _ hf hm =>
      intro hB
      have w741467 : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
      have hf' : ∀ m, ‖f.coeff m‖ ≤ 1 := by
        intro m
        by_cases w960052 : a = m
        · subst w960052
          rw [w741467, norm_zero]
          exact zero_le_one
        · have := hB m
          rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg w960052, zero_add] at this
      have hm' : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
        intro m
        rw [MvPolynomial.coeff_monomial]
        split_ifs with w960052
        · subst w960052
          have := hB a
          rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, w741467,
            add_zero] at this
        · rw [norm_zero]
          exact zero_le_one
      obtain ⟨h1, h2⟩ := hm hm'
      obtain ⟨h3, h4⟩ := hf hf'
      set w285131 := MvPolynomial.aeval x (MvPolynomial.monomial a b)
      set w341874 := MvPolynomial.aeval x f
      refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le h1 h3), ?_⟩
      have w694113 : e (MvPolynomial.aeval x (MvPolynomial.monomial a b + f)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (MvPolynomial.monomial a b + f)) *
            e (x i) =
          (e (w285131 + w341874) - e w285131 - e w341874) +
            (e w285131 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i
              (MvPolynomial.monomial a b)) * e (x i)) +
            (e w341874 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * e (x i)) := by
        simp only [w285131, w341874, map_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [w694113]
      refine w.map_add_le (w.map_add_le ((h.add w285131 w341874).trans ?_) h2) h4
      calc π * max (w w285131) (w w341874) ≤ π * 1 := mul_le_mul_right (max_le h1 h3) π
        _ = π := mul_one π
    | mul_X Q n hQ =>
      intro hB
      have hQ' : ∀ m, ‖Q.coeff m‖ ≤ 1 := fun m => by
        have := hB (m + Finsupp.single n 1)
        rwa [MvPolynomial.coeff_mul_X] at this
      obtain ⟨h1, h2⟩ := hQ hQ'
      set w045403 := MvPolynomial.aeval x Q
      have hX : MvPolynomial.aeval x (MvPolynomial.X n : MvPolynomial (Fin 3) K) = x n :=
        MvPolynomial.aeval_X x n
      refine ⟨by rw [map_mul, hX, map_mul]; exact mul_le_one' h1 (hxw n), ?_⟩
      have hs : ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) *
            e (x i) =
          x n * ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i) +
            w045403 * e (x n) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
          hX, Fin.sum_univ_three, w045403]
        fin_cases n <;> simp <;> ring
      have w694113 : e (MvPolynomial.aeval x (Q * MvPolynomial.X n)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) * e (x i) =
          (e (w045403 * x n) - w045403 * e (x n) - x n * e w045403) +
            x n * (e w045403 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i)) := by
        rw [hs, map_mul, hX]
        ring
      rw [w694113]
      refine w.map_add_le ((h.mul w045403 (x n)).trans ?_) ?_
      · calc π * (w w045403 * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' h1 (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w _ ≤ 1 * π := mul_le_mul' (hxw n) h2
          _ = π := one_mul π
  exact (key A hA).2

theorem w660580 {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : w075764 K w π e) {g k : F} (hk : w k = 1)
    (hq : w (g / k) ≤ 1) (hg : w (e g) ≤ π) (hk' : w (e k) ≤ π) : w (e (g / k)) ≤ π := by
  have w532320 : k ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hk
    exact zero_ne_one hk
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g w532320).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have w759487 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
  have key : w (k * e (g / k)) ≤ π := by
    rw [w759487]
    refine w.map_sub_le (w.map_sub_le hg ?_) ?_
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ 1 * π := mul_le_mul' hq hk'
        _ = π := one_mul π
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ ≤ π * (1 * 1) := mul_le_mul' le_rfl (mul_le_mul' hk.le hq)
        _ = π := by rw [mul_one, mul_one]
  rwa [map_mul, hk, one_mul] at key

theorem w577473 {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : w075764 K w π e) {u R : F} (hu : w u = 1)
    (hu' : w (e u) ≤ π) (hR : w (e R) ≤ π * w R) : w (e (u * R)) ≤ π * w (u * R) := by
  have e1 := h.mul u R
  rw [hu, one_mul] at e1
  have hw : w (u * R) = w R := by rw [map_mul, hu, one_mul]
  have w759487 : e (u * R) = (e (u * R) - u * e R - R * e u) + u * e R + R * e u := by ring
  rw [hw, w759487]
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hu, one_mul]
    exact hR
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hu' le_rfl

theorem w984772 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (hP : w440473 z c η)
    (hDz : D z ≠ 0) (a ρ : PadicAlgCl p) (ha : w668408 c a ρ) (δ δ' : F → F)
    (hδ : v090508 p (H.v a ρ) δ) (w472162 : v090508 p (H.v a ρ) δ')
    (hc : ∀ t : PadicAlgCl p, δ (algebraMap (PadicAlgCl p) F t) = δ' (algebraMap (PadicAlgCl p) F t)) :
    ∃ φ : F, ∀ g, H.v a ρ (δ' g - δ g - φ * D g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  obtain ⟨-, -, hz, hcz, -, -, w908940, hBi, hΦ, hloc⟩ := w388283 hE H hF a ρ ha
  have hρ : ρ ≠ 0 := ha.2.1
  have w100184 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  obtain ⟨y, hy⟩ : ∃ y : F,
      y = (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ := ⟨_, rfl⟩
  have w215061 : D y ≠ 0 := by
    have hy' : y = algebraMap (PadicAlgCl p) F ρ⁻¹ * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [hy, map_inv₀, div_eq_inv_mul]
    rw [hy', Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, map_sub,
      Derivation.map_algebraMap, sub_zero, smul_eq_mul]
    exact mul_ne_zero (by rw [map_inv₀]; exact inv_ne_zero w100184) hDz
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' y - δ y) / D y := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : F → F, e = fun g => δ' g - δ g - φ * D g := ⟨_, rfl⟩
  suffices key : ∀ g, H.v a ρ (e g) ≤ H.v a ρ (p : F) * H.v a ρ g by
    refine ⟨φ, fun g => ?_⟩
    have := key g
    rwa [he] at this
  have w686054 : w075764 (PadicAlgCl p) (H.v a ρ) (H.v a ρ (p : F)) e := by
    refine ⟨fun g h => ?_, fun g h => ?_, fun t => ?_⟩
    · have w759487 : e (g + h) - e g - e h =
          (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
        simp only [he, map_add]
        ring
      rw [w759487]
      exact (H.v a ρ).map_sub_le (w472162.add g h) (hδ.add g h)
    · have w759487 : e (g * h) - g * e h - h * e g =
          (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
        simp only [he, Derivation.leibniz, smul_eq_mul]
        ring
      rw [w759487]
      exact (H.v a ρ).map_sub_le (w472162.mul g h) (hδ.mul g h)
    · simp only [he, hc, Derivation.map_algebraMap, mul_zero, sub_self]
  have w681325 : e y = 0 := by
    simp only [he]
    rw [hφ, div_mul_cancel₀ _ w215061, sub_self]
  have hy1 : H.v a ρ y ≤ 1 := by
    have h1 := H.w290733 a ρ ha X
    rw [← hy, aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at h1
    exact h1.le
  have hpy : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval y P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval y P) := by
    intro P
    have h1 := w686054.v185148 hy1 w681325 P
    have h2 := H.w290733 a ρ ha P
    rw [← hy] at h2
    rw [h2]
    exact h1
  have hyz : aeval y (C a + C ρ * X) = z := by
    rw [hy]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hpz : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
    intro P
    have h1 := hpy (P.comp (C a + C ρ * X))
    rwa [aeval_comp, hyz] at h1
  have w333658 : z ≠ 0 := fun h0 => hE.free ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
  have w236709 : H.v a ρ (e z) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have h1 := hpz X
    rwa [aeval_X] at h1
  have w134867 : H.v a ρ (e z) ≤ H.v a ρ (p : F) := w236709.trans (mul_le_of_le_one_right' hz.le)
  have w144592 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤ H.v a ρ (p : F) := by
    have h1 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤
        H.v a ρ (p : F) * H.v a ρ (algebraMap (PadicAlgCl p) F c / z) :=
      w686054.v964276 w333658 (by rw [w686054.w220534, Valuation.map_zero]; exact zero_le) w236709
    exact h1.trans (mul_le_of_le_one_right' hcz.le)
  have hK : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F k) ≤ 1 := by
    intro k hk
    have h1 := w908940 (MvPolynomial.C k) (fun m => by
      rw [MvPolynomial.coeff_C]
      split_ifs <;> simp [hk])
    simpa [ev] using h1
  have hxw : ∀ n, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] n) ≤ 1 := by
    intro n
    fin_cases n
    exacts [hz.le, hcz.le, (hF.small a ρ ha).le]
  have hint : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      ∀ i m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
    intro A hA i m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have h1 : ((m i : PadicAlgCl p) + 1) = ((m i + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [h1]
    calc _ ≤ 1 * 1 :=
          mul_le_mul (hA _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : ∀ s t : F, H.v a ρ s ≤ 1 → H.v a ρ t ≤ H.v a ρ (p : F) →
      H.v a ρ (s * t) ≤ H.v a ρ (p : F) := by
    intro s t hs ht
    rw [map_mul]
    exact (mul_le_mul' hs ht).trans (one_mul _).le
  have w124301 : H.v a ρ (e η) ≤ H.v a ρ (p : F) := by
    have hG := w586863 (H.v a ρ) (H.v a ρ (p : F)) e w686054 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw Φ hE.int
    rw [← hE.root, Fin.sum_univ_three] at hG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hG
    have hd : ∀ i, H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i Φ)) ≤ 1 := fun i => w908940 _ (hint Φ hE.int i)
    have w759487 : e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) =
        (e η - (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 2 Φ) * e η)) +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) := by
      simp only [ev]
      ring
    calc H.v a ρ (e η) = H.v a ρ (e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ))) := by
          rw [map_mul, hΦ, mul_one]
      _ ≤ H.v a ρ (p : F) := by
          rw [w759487]
          exact (H.v a ρ).map_add_le ((H.v a ρ).map_add_le hG (hm _ _ (hd 0) w134867))
            (hm _ _ (hd 1) w144592)
  have hex : ∀ i, H.v a ρ (e (![z, algebraMap (PadicAlgCl p) F c / z, η] i)) ≤
      H.v a ρ (p : F) := by
    intro i
    fin_cases i
    exacts [w134867, w144592, w124301]
  have w397073 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (e (ev z c η A)) ≤ H.v a ρ (p : F) := by
    intro A hA
    have hG := w586863 (H.v a ρ) (H.v a ρ (p : F)) e w686054 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw A hA
    have hS := (H.v a ρ).map_sum_le (s := Finset.univ)
      (f := fun i => MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i A) * e (![z, algebraMap (PadicAlgCl p) F c / z, η] i))
      (fun i _ => hm _ _ (w908940 _ (hint A hA i)) (hex i))
    have h1 := (H.v a ρ).map_add_le hG hS
    rwa [sub_add_cancel] at h1
  intro g
  by_cases hg : g = 0
  · rw [hg, w686054.v665726, Valuation.map_zero]
    exact zero_le
  obtain ⟨P, Q, -, hP0, w307765, hmem, w455385⟩ := hP g hg
  have hPz : aeval z P ≠ 0 := fun h0 => hE.free ⟨P, hP0, h0⟩
  have hQz : aeval z Q ≠ 0 := fun h0 => hE.free ⟨Q, w307765, h0⟩
  have h1 := hloc _ hmem
  have h2 := hloc _ w455385
  have hvu : H.v a ρ (g * aeval z Q / aeval z P) = 1 := by
    have h3 : H.v a ρ (g * aeval z Q / aeval z P) * H.v a ρ (aeval z P / (g * aeval z Q)) = 1 := by
      rw [← map_mul, show g * aeval z Q / aeval z P * (aeval z P / (g * aeval z Q)) = 1 by
        field_simp, Valuation.map_one]
    refine le_antisymm h1 ?_
    calc (1 : Γ) = _ := h3.symm
      _ ≤ H.v a ρ (g * aeval z Q / aeval z P) * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hmem
  have w152904 : H.v a ρ (e (g * aeval z Q / aeval z P)) ≤ H.v a ρ (p : F) := by
    rw [hu]
    have hq : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤ 1 := by
      rw [← hu]
      exact h1
    exact w660580 w686054 (hBi B hB hB0) hq (w397073 A hA) (w397073 B hB)
  have w566702 : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  rw [w566702]
  exact w577473 w686054 hvu w152904 (w686054.v964276 hQz (hpz P) (hpz Q))

theorem w269014 : mk 0 0 = 1 := rfl

theorem w197529 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {t : K} (ht : t ≠ 0) : u (algebraMap K F t) = 1 := by
  have h0 : u (algebraMap K F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr ht
  rw [w968866 h0, hu.1, hu.2, neg_zero, w269014]

theorem w753718 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) (t : K) : u (algebraMap K F t) ≤ 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, Valuation.map_zero]
    exact zero_le
  · exact (w197529 hu ht).le

theorem w145101 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {f : F} {s : K} (h : u (f - algebraMap K F s) < 1) : u f ≤ 1 := by
  rw [← sub_add_cancel f (algebraMap K F s)]
  exact (u.map_add _ _).trans (max_le h.le (w753718 hu s))

theorem w223569 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1) (hg : u (g - algebraMap K F r) < 1) :
    u (f + g - algebraMap K F (s + r)) < 1 := by
  have e : f + g - algebraMap K F (s + r) =
      (f - algebraMap K F s) + (g - algebraMap K F r) := by
    rw [map_add]; ring
  rw [e]
  exact u.map_add_lt hf hg

theorem w563406 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1)
    (hg : u (g - algebraMap K F r) < 1) : u (f * g - algebraMap K F (s * r)) < 1 := by
  have e : f * g - algebraMap K F (s * r) =
      f * (g - algebraMap K F r) + algebraMap K F r * (f - algebraMap K F s) := by
    rw [map_mul]; ring
  rw [e]
  refine u.map_add_lt ?_ ?_
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (w145101 hu hf) le_rfl) ?_
    rw [one_mul]
    exact hg
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (w753718 hu r) le_rfl) ?_
    rw [one_mul]
    exact hf

theorem w475445 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {f : F} {s : K} (hs : s ≠ 0) (h : u (f - algebraMap K F s) < 1) :
    u (f⁻¹ - algebraMap K F s⁻¹) < 1 := by
  have h1 : u (algebraMap K F s) = 1 := w197529 hu hs
  have hf : u f = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt u (by rw [h1]; exact h)
  have w029106 : f ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hf
    exact zero_ne_one hf
  have hs0 : algebraMap K F s ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hs
  rw [map_inv₀, inv_sub_inv w029106 hs0, map_div₀, u.map_mul, hf, h1, mul_one, div_one,
    Valuation.map_sub_swap]
  exact h

theorem w970625 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {s r : K} (h : u (algebraMap K F s - algebraMap K F r) < 1) : s = r := by
  by_contra w713276
  rw [← map_sub, w197529 hu (sub_ne_zero.mpr w713276)] at h
  exact lt_irrefl _ h

theorem w459413 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) (x : Fin 3 → F) (q : Fin 3 → K)
    (hx : ∀ i, u (x i - algebraMap K F (q i)) < 1) (A : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval x A - algebraMap K F (MvPolynomial.eval q A)) < 1 := by
  induction A using MvPolynomial.induction_on with
  | C t =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add A B hA hB =>
    rw [map_add, MvPolynomial.eval_add]
    exact w223569 hA hB
  | mul_X A i hA =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact w563406 hu hA (hx i)

theorem w713596 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) (x : F) (b : K) (hx : u (x - algebraMap K F b) < 1) (P : K[X]) :
    u (aeval x P - algebraMap K F (P.eval b)) < 1 := by
  induction P using Polynomial.induction_on with
  | C t =>
    rw [aeval_C, eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add P Q hP hQ =>
    rw [map_add, eval_add]
    exact w223569 hP hQ
  | monomial n t h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact w563406 hu h hx

theorem w428407 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (b : PadicAlgCl p) (hb : w231743 c b) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u b (algebraMap (PadicAlgCl p) F t) = 1) ∧
    (∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (g - algebraMap (PadicAlgCl p) F r) < 1 →
      H.u b (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧ H.u b (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b f ≤ 1) ∧
    (∀ s r : PadicAlgCl p, H.u b (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r) < 1 → s = r) ∧
    (∀ i, ‖v749107 H η b i‖ < 1) ∧
    H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      H.u b (ev z c η A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (v749107 H η b) A)) < 1) ∧
    (∀ P : (PadicAlgCl p)[X], H.u b (aeval z P - algebraMap (PadicAlgCl p) F (P.eval b)) < 1) ∧
    MvPolynomial.eval (v749107 H η b) Φ = v749107 H η b 2 := by
  have hu : w877358 (PadicAlgCl p) (H.u b) := (H.place b hb).1
  have w088828 : w875373 (H.u b (z - algebraMap (PadicAlgCl p) F b)) = 1 := (H.place b hb).2
  have h0 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have w713276 : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h
      rw [h] at w088828
      simp [w875373] at w088828
    rw [w968866 w713276, hu.1 _, w088828, ← w269014]
    refine lt_of_le_of_ne (w557184.mpr (Or.inr ⟨rfl, by norm_num⟩)) ?_
    intro h
    have := w557184.mp h.symm.le
    norm_num at this
  have w872332 : ‖b‖ < 1 := hb.1
  have hc1 : ‖c / b‖ < 1 := by
    rcases hb.2 with hc | hc
    · rw [hc, zero_div, norm_zero]
      exact zero_lt_one
    · have w743982 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) hc
      rw [norm_div]
      exact (div_lt_one w743982).mpr hc
  have h1 : H.u b (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / b)) < 1 := by
    by_cases hc : c = 0
    · have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / b) = 0 := by
        rw [hc, zero_div, map_zero, zero_div, sub_zero]
      rw [e, Valuation.map_zero]
      exact zero_lt_one
    · have w055743 : b ≠ 0 := by
        rintro rfl
        rcases hb.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine w563406 hu ?_ (w475445 hu w055743 h0)
      rw [sub_self, Valuation.map_zero]
      exact zero_lt_one
  have w500537 : w231743 c b ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
      H.u b (η - algebraMap (PadicAlgCl p) F t) < 1 := ⟨hb, hF.value b hb⟩
  have htv : w514042 H η b = Classical.choose w500537.2 := by
    unfold w514042
    rw [dif_pos w500537]
  have hspec := Classical.choose_spec w500537.2
  have h2 : H.u b (η - algebraMap (PadicAlgCl p) F (w514042 H η b)) < 1 := by
    rw [htv]
    exact hspec.2
  have hx : ∀ i, H.u b (![z, algebraMap (PadicAlgCl p) F c / z, η] i -
      algebraMap (PadicAlgCl p) F (v749107 H η b i)) < 1 := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have w495259 := w459413 hu ![z, algebraMap (PadicAlgCl p) F c / z, η] (v749107 H η b) hx
  refine ⟨fun t ht => w197529 hu ht,
    fun f g s r hf hg => ⟨w223569 hf hg, w563406 hu hf hg⟩,
    fun f s hs h => w475445 hu hs h,
    fun f s h => w145101 hu h,
    fun s r h => w970625 hu h, ?_, h0, fun A => w495259 A,
    fun P => w713596 hu z b h0 P, ?_⟩
  · intro i
    fin_cases i
    · exact w872332
    · exact hc1
    · show ‖w514042 H η b‖ < 1
      rw [htv]
      exact hspec.1
  · have hΦ := w495259 Φ
    rw [← hE.root] at hΦ
    apply w970625 hu
    have e : algebraMap (PadicAlgCl p) F (MvPolynomial.eval (v749107 H η b) Φ) -
        algebraMap (PadicAlgCl p) F (v749107 H η b 2) =
        (η - algebraMap (PadicAlgCl p) F (v749107 H η b 2)) -
          (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (v749107 H η b) Φ)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hΦ)

theorem w081831 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have hc : A.coeff 0 = ∑ m ∈ A.support, A.coeff m * (if m = 0 then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact MvPolynomial.notMem_support_iff.mp h
  rw [MvPolynomial.eval_eq', hc, ← Finset.sum_sub_distrib]
  obtain ⟨m, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le A.support
    (fun m => A.coeff m * ∏ i, q i ^ m i - A.coeff m * (if m = 0 then 1 else 0))
  refine hle.trans_lt ?_
  rw [← mul_sub, norm_mul]
  have hd : ‖∏ i, q i ^ m i - (if m = 0 then (1 : PadicAlgCl p) else 0)‖ < 1 := by
    by_cases h0 : m = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte, sub_zero, norm_prod]
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by simpa using Finsupp.ne_iff.mp h0
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hlt : ‖q j ^ m j‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (hq j) hj
      have hle : ∏ k ∈ Finset.univ.erase j, ‖q k ^ m k‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq k).le)
      exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_lt hlt
  calc ‖A.coeff m‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hA m) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hd

theorem w484360 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have he := w081831 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at he
  exact lt_irrefl _ he

theorem w830382 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (w313712 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    1 - MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hc : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have e : ((m 2 : PadicAlgCl p) + 1) = ((m 2 + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [e]
    exact (mul_le_mul (hint _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h0 : (MvPolynomial.pderiv 2 Φ).coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
    rw [MvPolynomial.coeff_pderiv]
    simp
  have he := w081831 _ hc q hq
  rw [h0] at he
  intro h
  rw [← sub_eq_zero.mp h] at he
  have hm := IsUltrametricDist.norm_add_le_max (1 - Φ.coeff (Finsupp.single 2 1))
    (Φ.coeff (Finsupp.single 2 1))
  rw [sub_add_cancel, norm_one] at hm
  exact absurd hm (not_le.mpr (max_lt he w313712))

theorem w981033 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hF : H.w077896 η) (hP : w440473 z c η) (a b : PadicAlgCl p) (g : F) (hb : w231743 c b)
    (hg : H.u b g ≤ 1) :
    H.u b (v231836 l H η Φ a g) ≤ 1 := by
  obtain ⟨-, hI2, w568827, w381255, -, w398751, w942011, w108817, w134803, -⟩ := w428407 hE H hF b hb
  have rc : ∀ t : PadicAlgCl p,
      ∃ s : PadicAlgCl p, H.u b (algebraMap _ F t - algebraMap _ F s) < 1 :=
    fun t => ⟨t, by simp⟩
  have w492924 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f + g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s + r, (hI2 f g s r hs hr).1⟩
  have w353355 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f * g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s * r, (hI2 f g s r hs hr).2⟩
  have hsub : ∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap _ F s) < 1 →
      H.u b (g - algebraMap _ F r) < 1 → H.u b (f - g - algebraMap _ F (s - r)) < 1 := by
    intro f g s r hf hg
    have hn := (hI2 (algebraMap _ F (-1)) g (-1) r (by simp) hg).2
    have h := (hI2 f _ s _ hf hn).1
    have e : f + algebraMap _ F (-1) * g - algebraMap _ F (s + -1 * r) =
        f - g - algebraMap _ F (s - r) := by
      simp only [map_neg, map_one, map_add, map_mul, map_sub]
      ring
    rwa [e] at h
  have w742268 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f - g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s - r, hsub f g s r hs hr⟩
  have rpow : ∀ (f : F) (n : ℕ), (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f ^ n - algebraMap _ F s) < 1 := by
    intro f n hf
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact w353355 _ _ ih hf
  have w878372 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv]
    exact w353355 _ _ hf hg
  have w163062 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g ^ 2 - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv, ← inv_pow]
    exact w353355 _ _ hf (rpow _ 2 hg)
  have rev : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      ∃ s : PadicAlgCl p, H.u b (ev z c η A - algebraMap _ F s) < 1 := fun A => ⟨_, w108817 A⟩
  have w117468 : ∀ P : (PadicAlgCl p)[X],
      ∃ s : PadicAlgCl p, H.u b (aeval z P - algebraMap _ F s) < 1 :=
    fun P => ⟨_, w134803 P⟩
  have w220523 : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → ∃ s : PadicAlgCl p, H.u b ((ev z c η B)⁻¹ - algebraMap _ F s) < 1 :=
    fun B hB hB0 => ⟨_, w568827 _ _ (w484360 B hB hB0 _ w398751) (w108817 B)⟩
  have w674530 : ∀ f ∈ v807956 z c η, ∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1 := by
    rintro f ⟨A, B, -, hB, hB0, rfl⟩
    exact w878372 _ _ (rev A) (w220523 B hB hB0)
  have w110952 : ∃ s : PadicAlgCl p, H.u b (v357555 l z c a - algebraMap _ F s) < 1 := by
    unfold v357555
    by_cases hc0 : c = 0
    · subst hc0
      simp only [map_zero, zero_div, zero_mul, zero_sub]
      exact w742268 _ _ (rc 0) (rc _) |>.imp fun s hs => by simpa using hs
    · have w055743 : b ≠ 0 := by
        rintro rfl
        rcases hb with ⟨-, h | h⟩
        · exact hc0 h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have w744206 : ∃ s : PadicAlgCl p, H.u b (z⁻¹ - algebraMap _ F s) < 1 := ⟨_, w568827 z b w055743 w942011⟩
      exact w742268 _ _ (w353355 _ _ (w878372 _ _ (rc _) w744206) (w742268 _ _ (rc _) (w878372 _ _ (rc _) w744206))) (rc _)
  have rden : ∃ s : PadicAlgCl p,
      H.u b ((1 - ev z c η (MvPolynomial.pderiv 2 Φ))⁻¹ - algebraMap _ F s) < 1 := by
    have h1 : H.u b ((1 : F) - algebraMap (PadicAlgCl p) F 1) < 1 := by simp
    exact ⟨_, w568827 _ _ (w830382 Φ hE.int hE.one _ w398751)
      (hsub 1 _ 1 _ h1 (w108817 (MvPolynomial.pderiv 2 Φ)))⟩
  have w826965 : ∃ s : PadicAlgCl p, H.u b (e2 l H η Φ a - algebraMap _ F s) < 1 := by
    unfold e2
    exact w878372 _ _ (w492924 _ _ (w742268 _ _ (rev _) (rev _)) (w353355 _ _ (rev _) w110952)) rden
  have w103721 : ∀ A, ∃ s : PadicAlgCl p, H.u b (v696560 l H η Φ a A - algebraMap _ F s) < 1 := by
    intro A
    unfold v696560
    exact w492924 _ _ (w492924 _ _ (rev _) (w353355 _ _ (rev _) w110952)) (w353355 _ _ (rev _) w826965)
  suffices hs : ∃ s : PadicAlgCl p, H.u b (v231836 l H η Φ a g - algebraMap _ F s) < 1 by
    obtain ⟨s, hs⟩ := hs
    exact w381255 _ s hs
  unfold v231836
  split_ifs with hcst
  · exact rc _
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := w544345 hP hg0
  have hPz : aeval z (v918387 z c η g).P ≠ 0 := fun h => hE.free ⟨_, hR.P0, h⟩
  have hQz : aeval z (v918387 z c η g).Q ≠ 0 := fun h => hE.free ⟨_, hR.w828684, h⟩
  have hPQ : H.u b (aeval z (v918387 z c η g).P / aeval z (v918387 z c η g).Q) ≤ 1 := by
    have e : aeval z (v918387 z c η g).P / aeval z (v918387 z c η g).Q =
        g * (aeval z (v918387 z c η g).P / (g * aeval z (v918387 z c η g).Q)) := by
      field_simp
    rw [e, map_mul]
    obtain ⟨s, hs⟩ := w674530 _ hR.inv
    exact mul_le_one' hg (w381255 _ s hs)
  have hQb : (v918387 z c η g).Q.eval b ≠ 0 := by
    intro hQ
    obtain ⟨a', c', hac⟩ := hR.w073250
    have hPb : (v918387 z c η g).P.eval b ≠ 0 := by
      intro hP'
      have := congrArg (Polynomial.eval b) hac
      simp [hP', hQ] at this
    have hQs : H.u b (aeval z (v918387 z c η g).Q) < 1 := by
      simpa [hQ] using w134803 (v918387 z c η g).Q
    have hPi : H.u b (aeval z (v918387 z c η g).P)⁻¹ ≤ 1 := w381255 _ _ (w568827 _ _ hPb (w134803 _))
    have e : (1 : F) = aeval z (v918387 z c η g).Q * ((aeval z (v918387 z c η g).P)⁻¹ *
        (aeval z (v918387 z c η g).P / aeval z (v918387 z c η g).Q)) := by
      field_simp
    have h1 := congrArg (H.u b) e
    rw [map_one, map_mul, map_mul] at h1
    have hlt := mul_lt_one_of_lt_of_le hQs (mul_le_one' hPi hPQ)
    rw [← h1] at hlt
    exact lt_irrefl _ hlt
  have w726978 : ∃ s : PadicAlgCl p, H.u b ((aeval z (v918387 z c η g).Q)⁻¹ - algebraMap _ F s) < 1 :=
    ⟨_, w568827 _ _ hQb (w134803 _)⟩
  have w769371 := w220523 _ hR.w340831 hR.w858269
  exact w492924 _ _
    (w163062 _ _ (w353355 _ _ (w878372 _ _ (rev _) w769371)
      (w742268 _ _ (w353355 _ _ (w117468 _) (w117468 _)) (w353355 _ _ (w117468 _) (w117468 _)))) w726978)
    (w163062 _ _ (w353355 _ _ (w878372 _ _ (w117468 _) w726978)
      (w742268 _ _ (w353355 _ _ (w103721 _) (rev _)) (w353355 _ _ (rev _) (w103721 _)))) w769371)

theorem w713527 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

theorem w681932 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) (d : Fin 3 →₀ ℕ) (hd : d ≠ 0) : ‖∏ i ∈ d.support, q i ^ d i‖ < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext fun j => by simp [h j])
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hi)]
  have h1 : ‖q i ^ d i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ∏ j ∈ d.support.erase i, ‖q j ^ d j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hq j).le)
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1

theorem w152266 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q B - B.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q B - B.coeff 0 =
      MvPolynomial.eval q (B - MvPolynomial.C (B.coeff 0)) := by simp
  rw [e, MvPolynomial.eval_eq]
  apply w713527
  intro d hd
  have w579870 : d ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff] at hd
    apply hd
    simp
  have hc : ‖(B - MvPolynomial.C (B.coeff 0)).coeff d‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm w579870), sub_zero]
    exact hB d
  rw [norm_mul]
  calc _ ≤ 1 * ‖∏ i ∈ d.support, q i ^ d i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖∏ i ∈ d.support, q i ^ d i‖ := one_mul _
    _ < 1 := w681932 q hq d w579870

theorem w476061 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have hs := w152266 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at hs
  exact lt_irrefl _ hs

theorem w157768 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    MvPolynomial.eval q (1 - MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hint : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have hn : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at h
      exact h
    calc _ ≤ 1 * 1 := mul_le_mul (hΦ _) hn (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
    rw [MvPolynomial.coeff_pderiv]
    simpa using h1
  have hs := w152266 _ hint q hq
  have hlt : ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have e : MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) - (MvPolynomial.pderiv 2 Φ).coeff 0) +
          (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs h0)
  intro h
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem w876786 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (t : PadicAlgCl p) : u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (h1 t ht).le

theorem w806124 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (f : F) (s : PadicAlgCl p) (hs : s ≠ 0)
    (h : u (f - algebraMap (PadicAlgCl p) F s) < 1) : u f = 1 := by
  have hlt : u (f - algebraMap (PadicAlgCl p) F s) < u (algebraMap (PadicAlgCl p) F s) := by
    rw [h1 s hs]
    exact h
  have e : f = (f - algebraMap (PadicAlgCl p) F s) + algebraMap (PadicAlgCl p) F s := by ring
  rw [e, u.map_add_eq_of_lt_right hlt, h1 s hs]

theorem w700204 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : u x ≤ u y) : u (x / y) ≤ 1 := by
  have hy' : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
  rw [u.map_div, div_eq_mul_inv]
  calc u x * (u y)⁻¹ ≤ u y * (u y)⁻¹ := mul_le_mul' h le_rfl
    _ = 1 := mul_inv_cancel₀ hy'

theorem w690567 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (a : PadicAlgCl p) (ha : w231743 c a)
    (P : (PadicAlgCl p)[X]) : H.u a (aeval z (w841834 l a P)) ≤ H.u a (aeval z P) := by
  obtain ⟨hI1, -, -, -, -, -, w942011, -, w134803, -⟩ := w428407 hE H hF a ha
  by_cases hP0 : P = 0
  · subst hP0
    simp [w841834]
  obtain ⟨q, w158248, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 a
  set k := P.rootMultiplicity a with hk
  have hqa : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have w708448 : H.u a (aeval z q) = 1 := w806124 _ hI1 _ _ hqa (w134803 q)
  have hPz : H.u a (aeval z P) = H.u a (z - algebraMap (PadicAlgCl p) F a) ^ k := by
    conv_lhs => rw [w158248]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, w708448, mul_one]
  rw [hPz]
  unfold w841834
  rw [map_sum]
  apply Valuation.map_sum_le
  intro n hn
  have w999132 : k ≤ n := by
    rw [hk, Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact Polynomial.natTrailingDegree_le_of_mem_supp n hn
  have w922698 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≤ 1 := w942011.le
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact (mul_le_mul' (w876786 _ hI1 _) (pow_le_pow_right_of_le_one' w922698 w999132)).trans_eq
    (one_mul _)

theorem w800593 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (a : PadicAlgCl p) (ha : w231743 c a)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : H.u a (v696560 l H η Φ a A) ≤ 1 := by
  obtain ⟨hI1, -, w568827, w381255, -, w398751, w942011, w108817, -, -⟩ := w428407 hE H hF a ha
  have w000881 : ∀ B, H.u a (ev z c η B) ≤ 1 := fun B => w381255 _ _ (w108817 B)
  have hcst := w876786 (H.u a) hI1
  have he1 : H.u a (v357555 l z c a) ≤ 1 := by
    by_cases hc : c = 0
    · simp [v357555, hc, E]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rcases ha.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have hzi : H.u a z⁻¹ ≤ 1 := w381255 _ _ (w568827 z a ha0 w942011)
      unfold v357555
      simp only [div_eq_mul_inv]
      refine ((H.u a).map_sub _ _).trans (max_le ?_ (hcst _))
      rw [(H.u a).map_mul, (H.u a).map_mul]
      refine mul_le_one' (mul_le_one' (hcst _) hzi) (((H.u a).map_sub _ _).trans (max_le
        (hcst _) ?_))
      rw [(H.u a).map_mul]
      exact mul_le_one' (hcst _) hzi
  have hden : H.u a (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have w713276 := w157768 Φ hE.int hE.one (v749107 H η a) w398751
    have h1 := w108817 (1 - MvPolynomial.pderiv 2 Φ)
    have w039659 : ev z c η (1 - MvPolynomial.pderiv 2 Φ) = 1 - ev z c η (MvPolynomial.pderiv 2 Φ) :=
      by unfold ev; rw [map_sub, map_one]
    rw [w039659] at h1
    exact w806124 _ hI1 _ _ w713276 h1
  have w441559 : H.u a (e2 l H η Φ a) ≤ 1 := by
    unfold e2
    rw [(H.u a).map_div, hden, div_one]
    refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_sub _ _).trans
      (max_le (w000881 _) (w000881 _))) ?_)
    rw [(H.u a).map_mul]
    exact mul_le_one' (w000881 _) he1
  unfold v696560
  refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_add _ _).trans
    (max_le (w000881 _) ?_)) ?_)
  · rw [(H.u a).map_mul]
    exact mul_le_one' (w000881 _) he1
  · rw [(H.u a).map_mul]
    exact mul_le_one' (w000881 _) w441559

theorem w371633 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hF : H.w077896 η) (hP : w440473 z c η) (a : PadicAlgCl p) (ha : w231743 c a) (g : F) :
    H.u a (v231836 l H η Φ a g) ≤ H.u a g := by
  obtain ⟨hI1, -, -, w381255, -, w398751, -, w108817, -, -⟩ := w428407 hE H hF a ha
  by_cases hc : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hc
    rw [w427023]
    by_cases ht : t = 0
    · simp [ht]
    · rw [hI1 t ht]
      exact w876786 _ hI1 _
  have hg0 : g ≠ 0 := fun h => hc ⟨0, by rw [h, map_zero]⟩
  have w926297 := w544345 hP hg0
  unfold v231836
  rw [dif_neg hc]
  generalize v918387 z c η g = R at w926297 ⊢
  obtain ⟨-, hP0, w307765, hA, hB, hB0, heq, hinv⟩ := w926297
  have hp : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hP0, h⟩
  have hq : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, w307765, h⟩
  have w955620 : H.u a (ev z c η R.B) = 1 :=
    w806124 _ hI1 _ _ (w476061 R.B hB hB0 _ w398751) (w108817 R.B)
  have hB' : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at w955620
    exact zero_ne_one w955620
  have w671926 : ev z c η R.A ≠ 0 := by
    intro h
    rw [h, zero_div] at heq
    exact div_ne_zero (mul_ne_zero hg0 hq) hp heq
  have w020695 : H.u a (ev z c η R.A) = 1 := by
    obtain ⟨A', B', -, hB1, w871779, w681963⟩ := hinv
    have w421581 : H.u a (ev z c η B') = 1 :=
      w806124 _ hI1 _ _ (w476061 B' hB1 w871779 _ w398751) (w108817 B')
    have hx : H.u a (aeval z R.P / (g * aeval z R.Q)) ≤ 1 := by
      rw [w681963]
      change H.u a (ev z c η A' / ev z c η B') ≤ 1
      rw [(H.u a).map_div, w421581, div_one]
      exact w381255 _ _ (w108817 A')
    have w632905 : aeval z R.P / (g * aeval z R.Q) = (ev z c η R.A / ev z c η R.B)⁻¹ := by
      rw [← heq, inv_div]
    have hy : H.u a (ev z c η R.A / ev z c η R.B) ≤ 1 := by
      rw [(H.u a).map_div, w955620, div_one]
      exact w381255 _ _ (w108817 _)
    have w865456 : H.u a (ev z c η R.A / ev z c η R.B) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero w671926 hB')
    rw [w632905, (H.u a).map_inv] at hx
    have h1 : H.u a (ev z c η R.A / ev z c η R.B) = 1 := by
      refine le_antisymm hy ?_
      calc (1 : Γ) = H.u a (ev z c η R.A / ev z c η R.B) *
            (H.u a (ev z c η R.A / ev z c η R.B))⁻¹ := (mul_inv_cancel₀ w865456).symm
        _ ≤ H.u a (ev z c η R.A / ev z c η R.B) * 1 := mul_le_mul' le_rfl hx
        _ = H.u a (ev z c η R.A / ev z c η R.B) := mul_one _
    rw [(H.u a).map_div, w955620, div_one] at h1
    exact h1
  have hg : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [← heq]
    field_simp
  have hW : H.u a (g * (aeval z (w841834 l a R.P) / aeval z R.P - aeval z (w841834 l a R.Q) / aeval z R.Q
      + v696560 l H η Φ a R.A / ev z c η R.A - v696560 l H η Φ a R.B / ev z c η R.B)) ≤ H.u a g := by
    rw [(H.u a).map_mul]
    refine (mul_le_mul' le_rfl ?_).trans_eq (mul_one _)
    refine ((H.u a).map_sub _ _).trans (max_le (((H.u a).map_add _ _).trans (max_le
      (((H.u a).map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · exact w700204 _ hp (w690567 l hE H hF a ha R.P)
    · exact w700204 _ hq (w690567 l hE H hF a ha R.Q)
    · exact w700204 _ w671926 ((w800593 l hE H hF a ha R.A).trans_eq w020695.symm)
    · exact w700204 _ hB' ((w800593 l hE H hF a ha R.B).trans_eq w955620.symm)
  convert hW using 2
  rw [hg]
  field_simp
  ring

theorem w862479 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem w256583 {p : ℕ} [Fact p.Prime] (x1 w838305 w862646 w023185 : PadicAlgCl p) (C : ℝ)
    (h1 : ‖x1‖ ≤ C) (h2 : ‖w838305‖ ≤ C) (h3 : ‖w862646‖ ≤ C) (h4 : ‖w023185‖ ≤ C) :
    ‖x1 + w838305 - w862646 - w023185‖ ≤ C :=
  (w862479 _ _).trans (max_le ((w862479 _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) h4)

theorem w111238 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w657278 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖MvPolynomial.eval q A‖ ≤ 1 := by
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (hA m) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hq i)

theorem w774031 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q A - A.coeff 0 =
      MvPolynomial.eval q (A - MvPolynomial.C (A.coeff 0)) := by
    rw [map_sub, MvPolynomial.eval_C]
  rw [e, MvPolynomial.eval_eq']
  refine w111238 _ _ fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      if_pos rfl, sub_self] at hm
    exact hm rfl
  have hc : ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm hm0), sub_zero]
    exact hA m
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm0 (Finsupp.ext h)
  rw [norm_mul, ← Finset.mul_prod_erase Finset.univ (fun j => q j ^ m j) (Finset.mem_univ i),
    norm_mul]
  have h1 : ‖q i ^ m i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ‖∏ j ∈ Finset.univ.erase i, q j ^ m j‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq j).le
  refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hc) ?_
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 h2

theorem w590739 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : ‖MvPolynomial.eval q B‖ = 1 := by
  have h := w774031 B hB q hq
  have e : MvPolynomial.eval q B = B.coeff 0 + (MvPolynomial.eval q B - B.coeff 0) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hB0]; exact h.ne'), hB0]
  exact max_eq_left h.le

theorem w790351 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  push_cast at h
  exact mul_le_one₀ (hA _) (norm_nonneg _) h

theorem w954532 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : (w841834 l a P).eval a = E l (P.eval a) := by
  have h0 : (P.comp (X + C a)).coeff 0 = P.eval a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  unfold w841834
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self]
  by_cases hs : 0 ∈ (P.comp (X + C a)).support
  · rw [Finset.sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, mul_zero])
      (fun h => absurd hs h), pow_zero, mul_one, h0]
  · rw [Finset.sum_eq_zero (fun n hn => by
      rw [zero_pow (fun h => hs (h ▸ hn)), mul_zero])]
    rw [Polynomial.notMem_support_iff.mp hs] at h0
    rw [← h0]
    simp [E]

theorem w335198 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (q : Fin 3 → PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.eval q (w856463 l q A) = E l (MvPolynomial.eval q A) := by
  have hr : MvPolynomial.constantCoeff.comp (MvPolynomial.aeval
      (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) :
        MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          MvPolynomial (Fin 3) (PadicAlgCl p)).toRingHom = MvPolynomial.eval q :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  have h0 : (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff 0 =
      MvPolynomial.eval q A := DFunLike.congr_fun hr A
  unfold w856463
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X,
    sub_self]
  by_cases hs : (0 : Fin 3 →₀ ℕ) ∈
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support
  · rw [Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd hs h), h0]
    · simp
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hm (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  · rw [Finset.sum_eq_zero (fun m hm => ?_)]
    · rw [MvPolynomial.notMem_support_iff.mp hs] at h0
      rw [← h0]
      simp [E]
    · have hm0 : m ≠ 0 := fun h => hs (h ▸ hm)
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hm0 (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

theorem w241202 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 := by
  have e : f + g - algebraMap (PadicAlgCl p) F (s + r) =
      (f - algebraMap (PadicAlgCl p) F s) + (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hf hg)

theorem w466129 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f - g - algebraMap (PadicAlgCl p) F (s - r)) < 1 := by
  have e : f - g - algebraMap (PadicAlgCl p) F (s - r) =
      (f - algebraMap (PadicAlgCl p) F s) - (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hf hg)

theorem w471190 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (s : PadicAlgCl p) :
    w (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F s) < 1 := by
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem w225296 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hm : ∀ (f g : F) (s r : PadicAlgCl p), w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (g - algebraMap (PadicAlgCl p) F r) < 1 →
      w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧
        w (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1)
    (hi : ∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1)
    {f g : F} {s r : PadicAlgCl p} (hr : r ≠ 0)
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f / g - algebraMap (PadicAlgCl p) F (s / r)) < 1 := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hm _ _ _ _ hf (hi _ _ hr hg)).2

theorem w005006 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : w396384 p l) (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (a : PadicAlgCl p) (ha : w231743 c a) :
    ∃ v : PadicAlgCl p, H.u a (v357555 l z c a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, w399631, w514551, -, -, -, w771264, -, -, -⟩ := w428407 hE H hF a ha
  by_cases hc : c = 0
  · refine ⟨0, ?_, by simp⟩
    have e : v357555 l z c a = 0 := by simp [v357555, E, hc]
    rw [e, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · rw [norm_zero] at h
      exact absurd h (not_lt.mpr (norm_nonneg c))
  have hzi := w514551 _ _ ha0 w771264
  have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (w399631 _ _ _ _ (w471190 _ c) hzi).2
  have w081051 : H.u a (algebraMap (PadicAlgCl p) F (E l a) / z -
      algebraMap (PadicAlgCl p) F (E l a / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (w399631 _ _ _ _ (w471190 _ _) hzi).2
  have w660186 := w466129 _ (w471190 (H.u a) (l c)) w081051
  have w573381 := w466129 _ (w399631 _ _ _ _ hcz w660186).2 (w471190 (H.u a) (E l (c / a)))
  refine ⟨_, w573381, ?_⟩
  have w686179 : E l a / a = l a := by
    unfold E
    rw [mul_comm, mul_div_assoc, div_self ha0, mul_one]
  have hca : a * (c / a) = c := by field_simp
  have e : c / a * (l c - E l a / a) - E l (c / a) =
      c / a * (l (a * (c / a)) - l a - l (c / a)) := by
    rw [w686179, hca]
    unfold E
    ring
  rw [e, norm_mul]
  have h1 : ‖c / a‖ ≤ 1 := by
    rw [norm_div]
    rcases ha.2 with h | h
    · exact absurd h hc
    · exact (div_le_one (norm_pos_iff.mpr ha0)).mpr h.le
  calc ‖c / a‖ * ‖l (a * (c / a)) - l a - l (c / a)‖ ≤ 1 * ‖(p : PadicAlgCl p)‖ :=
        mul_le_mul h1 (hl.1 a (c / a) ha0 (div_ne_zero hc ha0)) (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem w758565 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : w396384 p l) (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (a : PadicAlgCl p) (ha : w231743 c a) :
    ∃ v : PadicAlgCl p, H.u a (e2 l H η Φ a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, w399631, w514551, -, -, w852352, -, w743392, -, w891766⟩ := w428407 hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := w005006 l hl hE H hF a ha
  have hT := w743392 (w856463 l (v749107 H η a) Φ)
  rw [w335198] at hT
  have hX := w743392 (w856463 l (v749107 H η a) (MvPolynomial.X 2))
  rw [w335198, MvPolynomial.eval_X] at hX
  have w110546 := w743392 (MvPolynomial.pderiv 1 Φ)
  have w469865 := w743392 (MvPolynomial.pderiv 2 Φ)
  have w313712 : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have hden := w466129 _ w313712 w469865
  have hnum := w241202 _ (w466129 _ hT hX) (w399631 _ _ _ _ w110546 h1).2
  have hn2 : ‖MvPolynomial.eval (v749107 H η a) (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have h := w774031 _ (w790351 Φ hE.int 2) (v749107 H η a) w852352
    have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
      rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    have e : MvPolynomial.eval (v749107 H η a) (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval (v749107 H η a) (MvPolynomial.pderiv 2 Φ) -
          (MvPolynomial.pderiv 2 Φ).coeff 0) + (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h h0)
  have w265318 : ‖1 - MvPolynomial.eval (v749107 H η a) (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg,
      max_eq_left hn2.le]
    rw [norm_one, norm_neg]
    exact hn2.ne'
  have w567160 : 1 - MvPolynomial.eval (v749107 H η a) (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at w265318
    exact zero_ne_one w265318
  unfold e2
  refine ⟨_, w225296 _ w399631 w514551 w567160 hnum hden, ?_⟩
  rw [w891766, sub_self, zero_add, norm_div, w265318, div_one, norm_mul]
  have hb := w657278 _ (w790351 Φ hE.int 1) (v749107 H η a)
    (fun i => (w852352 i).le)
  calc _ ≤ 1 * ‖(p : PadicAlgCl p)‖ := mul_le_mul hb hv1 (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem w384345 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : w396384 p l) (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (a : PadicAlgCl p) (ha : w231743 c a) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ v : PadicAlgCl p, H.u a (v696560 l H η Φ a A - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v - E l (MvPolynomial.eval (v749107 H η a) A)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, w399631, -, -, -, w852352, -, w743392, -, -⟩ := w428407 hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := w005006 l hl hE H hF a ha
  obtain ⟨v2, h2, w291978⟩ := w758565 l hl hE H hF a ha
  have hT := w743392 (w856463 l (v749107 H η a) A)
  rw [w335198] at hT
  have w456038 := (w399631 _ _ _ _ (w743392 (MvPolynomial.pderiv 1 A)) h1).2
  have w475049 := (w399631 _ _ _ _ (w743392 (MvPolynomial.pderiv 2 A)) h2).2
  unfold v696560
  refine ⟨_, w241202 _ (w241202 _ hT w456038) w475049, ?_⟩
  rw [add_assoc, add_sub_cancel_left]
  have w747348 := w657278 _ (w790351 A hA 1) (v749107 H η a)
    (fun i => (w852352 i).le)
  have w583709 := w657278 _ (w790351 A hA 2) (v749107 H η a)
    (fun i => (w852352 i).le)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul w747348 hv1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul w583709 w291978 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem w079539 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hF : H.w077896 η) (a : PadicAlgCl p) (ha : w231743 c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) (R : v208099 p) (hR : R.w767388 z c η g) :
    ‖MvPolynomial.eval (v749107 H η a) R.A‖ = 1 ∧ ‖MvPolynomial.eval (v749107 H η a) R.B‖ = 1 ∧
      R.Q.eval a ≠ 0 ∧ t = MvPolynomial.eval (v749107 H η a) R.A /
        MvPolynomial.eval (v749107 H η a) R.B * (R.P.eval a / R.Q.eval a) := by
  obtain ⟨w674330, w399631, w514551, -, w760360, w852352, -, w743392, w314678, -⟩ := w428407 hE H hF a ha
  have huniq : ∀ (f : F) (s r : PadicAlgCl p), H.u a (f - algebraMap (PadicAlgCl p) F s) < 1 →
      H.u a (f - algebraMap (PadicAlgCl p) F r) < 1 → s = r := by
    intro f s r hs hr
    apply w760360
    have e : algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r =
        (f - algebraMap (PadicAlgCl p) F r) - (f - algebraMap (PadicAlgCl p) F s) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr hs)
  have hβ : ‖MvPolynomial.eval (v749107 H η a) R.B‖ = 1 :=
    w590739 _ hR.w340831 hR.w858269 _ w852352
  have w814361 : MvPolynomial.eval (v749107 H η a) R.B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have hx := w225296 _ w399631 w514551 w814361 (w743392 R.A) (w743392 R.B)
  have hP0 : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hR.P0, h⟩
  have w307765 : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, hR.w828684, h⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, w674330 t ht] at hg
    exact lt_irrefl _ hg
  have heq : g * aeval z R.Q = ev z c η R.A / ev z c η R.B * aeval z R.P := by
    rw [← hR.eq, div_mul_cancel₀ _ hP0]
  have w456038 := (w399631 _ _ _ _ hg (w314678 R.Q)).2
  have w475049 := (w399631 _ _ _ _ hx (w314678 R.P)).2
  rw [heq] at w456038
  have w137697 := huniq _ _ _ w456038 w475049
  obtain ⟨A', B', hA', hB', w632791, hy⟩ := hR.inv
  have hβ' : ‖MvPolynomial.eval (v749107 H η a) B'‖ = 1 := w590739 _ hB' w632791 _ w852352
  have w394768 : MvPolynomial.eval (v749107 H η a) B' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ'
    exact zero_ne_one hβ'
  have hy' := w225296 _ w399631 w514551 w394768 (w743392 A') (w743392 B')
  have hy2 : ev z c η A' / ev z c η B' = aeval z R.P / (g * aeval z R.Q) := hy.symm
  have hxy : ev z c η R.A / ev z c η R.B * (ev z c η A' / ev z c η B') = 1 := by
    rw [hy2, ← hR.eq, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hP0 (mul_ne_zero hg0 w307765))]
    ring
  have w303567 := (w399631 _ _ _ _ hx hy').2
  rw [hxy] at w303567
  have w313712 : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have h1 := huniq _ _ _ w303567 w313712
  have hα1 : ‖MvPolynomial.eval (v749107 H η a) R.A‖ ≤ 1 :=
    w657278 _ hR.w090924 _ (fun i => (w852352 i).le)
  have w433219 : ‖MvPolynomial.eval (v749107 H η a) A'‖ ≤ 1 :=
    w657278 _ hA' _ (fun i => (w852352 i).le)
  have hn := congrArg norm h1
  rw [norm_mul, norm_div, norm_div, hβ, hβ', div_one, div_one, norm_one] at hn
  have hα : ‖MvPolynomial.eval (v749107 H η a) R.A‖ = 1 := by
    refine le_antisymm hα1 ?_
    nlinarith [norm_nonneg (MvPolynomial.eval (v749107 H η a) R.A),
      norm_nonneg (MvPolynomial.eval (v749107 H η a) A')]
  have hα0 : MvPolynomial.eval (v749107 H η a) R.A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    exact zero_ne_one hα
  have hQa : R.Q.eval a ≠ 0 := by
    intro h
    rw [h, mul_zero] at w137697
    have hPa : R.P.eval a = 0 :=
      (mul_eq_zero.mp w137697.symm).resolve_left (div_ne_zero hα0 w814361)
    obtain ⟨u, v, huv⟩ := hR.w073250
    have := congrArg (Polynomial.eval a) huv
    simp [Polynomial.eval_add, Polynomial.eval_mul, hPa, h] at this
  refine ⟨hα, hβ, hQa, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hQa, w137697]

theorem w623626 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (hl : w396384 p l) (α β w563048 w535769 dα w488982 : PadicAlgCl p) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hQ : w535769 ≠ 0) (w858666 : ‖dα - E l α‖ ≤ ‖(p : PadicAlgCl p)‖)
    (w787461 : ‖w488982 - E l β‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖α / β * (E l w563048 * w535769 - w563048 * E l w535769) / w535769 ^ 2 + w563048 / w535769 * (dα * β - α * w488982) / β ^ 2 -
      α / β * (w563048 / w535769) * l (α / β * (w563048 / w535769))‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖α / β * (w563048 / w535769)‖ := by
  obtain ⟨-, -, -, hm, hd, -, -⟩ := w741761 l hl
  have w814361 : β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have w456038 := hd w563048 w535769 hQ
  have w475049 := hd α β w814361
  have w303567 := hm (α / β) (w563048 / w535769)
  have hsn : ‖α / β‖ = 1 := by rw [norm_div, hα, hβ, div_one]
  set s := α / β with hs
  set r := w563048 / w535769 with hr
  have e : s * (E l w563048 * w535769 - w563048 * E l w535769) / w535769 ^ 2 + r * (dα * β - α * w488982) / β ^ 2 -
      s * r * l (s * r) =
      s * ((E l w563048 * w535769 - w563048 * E l w535769) / w535769 ^ 2 - E l r) +
        r * (((dα - E l α) * β - α * (w488982 - E l β)) / β ^ 2) -
        r * (E l s - (E l α * β - α * E l β) / β ^ 2) -
        (E l (s * r) - s * E l r - r * E l s) := by
    simp only [E]
    ring
  have hsr : ‖s * r‖ = ‖r‖ := by rw [norm_mul, hsn, one_mul]
  rw [e, hsr]
  have hp := norm_nonneg ((p : ℕ) : PadicAlgCl p)
  refine w256583 _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [norm_mul, hsn, one_mul, norm_sub_rev]
    exact w456038
  · have hb2 : ∀ x : PadicAlgCl p, ‖x / β ^ 2‖ = ‖x‖ := fun x => by
      rw [norm_div, norm_pow, hβ, one_pow, div_one]
    rw [norm_mul, hb2, mul_comm]
    refine mul_le_mul_of_nonneg_right ((w862479 _ _).trans (max_le ?_ ?_))
      (norm_nonneg _)
    · rw [norm_mul, hβ, mul_one]
      exact w858666
    · rw [norm_mul, hα, one_mul]
      exact w787461
  · rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (w475049.trans ?_) (norm_nonneg _)
    rw [hsn, mul_one]
  · refine w303567.trans (le_of_eq ?_)
    rw [hsn, one_mul]

theorem w260501 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : w396384 p l)
    (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (hP : w440473 z c η)
    (a : PadicAlgCl p) (ha : w231743 c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ t' : PadicAlgCl p, H.u a (v231836 l H η Φ a g - algebraMap (PadicAlgCl p) F t') < 1 ∧
      ‖t' - t * l t‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖ := by
  obtain ⟨-, w399631, w514551, -, w760360, -, -, w743392, w314678, -⟩ := w428407 hE H hF a ha
  by_cases hcst : ∃ s : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F s
  · obtain ⟨s, rfl⟩ := hcst
    have hs : s = t := w760360 _ _ hg
    refine ⟨t * l t, ?_, by rw [sub_self, norm_zero]; positivity⟩
    rw [w427023, hs, sub_self, map_zero]
    exact zero_lt_one
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := w544345 hP hg0
  obtain ⟨hα, hβ, hQa, w710418⟩ := w079539 hE H hF a ha g t ht hg _ hR
  obtain ⟨dα, w858666, w978858⟩ := w384345 l hl hE H hF a ha _ hR.w090924
  obtain ⟨w488982, w787461, w076973⟩ := w384345 l hl hE H hF a ha _ hR.w340831
  have w814361 : MvPolynomial.eval (v749107 H η a) (v918387 z c η g).B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have w365380 := w743392 (v918387 z c η g).A
  have w769371 := w743392 (v918387 z c η g).B
  have w190416 := w314678 (v918387 z c η g).P
  have w600159 := w314678 (v918387 z c η g).Q
  have w855445 := w314678 (w841834 l a (v918387 z c η g).P)
  have w950526 := w314678 (w841834 l a (v918387 z c η g).Q)
  rw [w954532] at w855445 w950526
  have x1 := w225296 _ w399631 w514551 w814361 w365380 w769371
  have w838305 := w466129 _ (w399631 _ _ _ _ w855445 w600159).2 (w399631 _ _ _ _ w190416 w950526).2
  have xQ := (w399631 _ _ _ _ w600159 w600159).2
  rw [← pow_two, ← pow_two] at xQ
  have w023185 := w225296 _ w399631 w514551 (pow_ne_zero 2 hQa) (w399631 _ _ _ _ x1 w838305).2 xQ
  have w223984 := w225296 _ w399631 w514551 hQa w190416 w600159
  have y2 := w466129 _ (w399631 _ _ _ _ w858666 w769371).2 (w399631 _ _ _ _ w365380 w787461).2
  have w201393 := (w399631 _ _ _ _ w769371 w769371).2
  rw [← pow_two, ← pow_two] at w201393
  have w822701 := w225296 _ w399631 w514551 (pow_ne_zero 2 w814361) (w399631 _ _ _ _ w223984 y2).2 w201393
  unfold v231836
  rw [dif_neg hcst]
  refine ⟨_, w241202 _ w023185 w822701, ?_⟩
  subst w710418
  exact w623626 l hl _ _ _ _ _ _ hα hβ hQa w978858 w076973

end w135757

theorem w135757 : w801586 := by
  intro hS hW hX p _ F _ _ D l z c η Φ hl hE hDz
  obtain ⟨H, hF⟩ := hS p F D z c η Φ hE
  have hP : w440473 z c η := hW p F D z c η Φ hE H hF
  have hap : ∀ a ρ, w668408 c a ρ → v090508 p (H.v a ρ) (w135757.v231836 l H η Φ a) := by
    intro a ρ ha
    obtain ⟨δ', w472162, h0, hc⟩ := hX p F D l z c η Φ hl hE H hF a ρ ha
    have hd := w135757.w938554 l hl hE H hF hP a ρ ha δ' w472162 h0 hc
    refine w135757.v558136 (H.v a ρ) _ δ' w472162 hd ?_
    have e : w135757.v231836 l H η Φ a (p : F) - (p : F) =
        (w135757.v231836 l H η Φ a (p : F) - δ' (p : F)) + (δ' (p : F) - (p : F)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hd _) w472162.prime)
  refine ⟨⟨H, w135757.v231836 l H η Φ, hap,
    fun a t => w135757.w427023 l H η Φ a t,
    fun a b ρ ha hb hab => ?_,
    fun a b g hb hg => w135757.w981033 l hE H hF hP a b g hb hg,
    fun a g ha => ⟨w135757.w371633 l hE H hF hP a ha g,
      fun t ht hg => w135757.w260501 l hl hE H hF hP a ha g t ht hg⟩⟩, hF, hP⟩
  have w789555 : H.v a ρ = H.v b ρ := H.w118672 a ρ b ρ ha hb rfl hab
  have hb' := hap b ρ hb
  rw [← w789555] at hb'
  exact w135757.w984772 hE H hF hP hDz a ρ ha _ _ (hap a ρ ha) hb'
    (fun t => by rw [w135757.w427023, w135757.w427023])

end w439130.w057554
