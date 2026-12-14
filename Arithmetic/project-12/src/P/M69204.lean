import P.M68678

noncomputable section

namespace w439130.w057554

open w439130.w469703
open Classical


namespace w958865

def w885907 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' w885907

theorem w093218 : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [w885907, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def w836739 (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def w626337 (p : ℕ) [Fact p.Prime] : Type := Quotient (w836739 p)

def rep {p : ℕ} [Fact p.Prime] (q : w626337 p) : PadicAlgCl p := (Quotient.out q).1

theorem w537716 {p : ℕ} [Fact p.Prime] (q : w626337 p) : ‖rep q‖ = 1 := (Quotient.out q).2

def v122109 (p : ℕ) [Fact p.Prime] : w626337 p := Quotient.mk _ ⟨1, norm_one⟩

structure w279396 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  w492105 : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def w634286 {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def w085686 (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def w676021 {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def w448813 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ v090508 p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, w553964 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure w199544 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)) (w285021 : w289150 l D zp (α⁻¹ ^ 3))
    (w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (w626337 p)) → Valuation F Γ) : Prop where
  w282760 : w396384 p l
  flow : v078632 D
  w641148 : 1 < ‖α‖
  w881442 : w279396 D α X Y Z
  w772907 : w279396 D α Z X Y
  w733527 : zp = Z / X
  w140267 : w156639.tov930451.w077896 (Z / algebraMap (PadicAlgCl p) F α)
  w174450 : w440473 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  w515522 : w285021.tov930451.w077896 (Y / algebraMap (PadicAlgCl p) F α)
  w042073 : w440473 zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  w878824 : ∀ q, (w776185 q).tov930451.w077896 (Z / algebraMap (PadicAlgCl p) F α)
  w842797 : ∀ q, w440473 (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  w165781 : w448813 w156639 true (w none)
  w422136 : w448813 w285021 false (w (some none))
  w497789 : ∀ q, w448813 (w776185 q) true (w (some (some q)))

def w579066 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (w626337 p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (v122109 p)))).map proj w093218

def w098721 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)) (w285021 : w289150 l D zp (α⁻¹ ^ 3))
    (w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (w626337 p)) → F → F
  | none => w156639.δ 0
  | some none => w285021.δ 0
  | some (some q) => (w776185 q).δ 0

def w391663 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (w626337 p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def w352117 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (w626337 p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def w887793 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (w776185 : ∀ (j : Fin 3) (q : w626337 p), w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, w289150 l D (w391663 v i) (w352117 α i)
  | (j, none) => w156639 j
  | (j, some q) => w776185 j q

structure w889322 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (w776185 : ∀ (j : Fin 3) (q : w626337 p), w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  w282760 : w396384 p l
  flow : v078632 D
  w641148 : 1 < ‖α‖
  w881442 : ∀ j, w279396 D α (v j) (v (j + 1)) (v (j + 2))
  w140267 : ∀ j, (w156639 j).tov930451.w077896 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  w174450 : ∀ j, w440473 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  w878824 : ∀ j q, (w776185 j q).tov930451.w077896 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  w842797 : ∀ j q, w440473 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def w533252 {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (w626337 p)) → (Fin 3 × Option (w626337 p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem w896461 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have w014952 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have w853793 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul w014952 w853793, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem w667149 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, w896461 α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem w081084 {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (w728137 : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at w728137
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, w728137, sub_self, zero_div]

open Polynomial in
theorem w154681 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (w728137 : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := w081084 _ a b c hsum w728137
    simpa [hg] using this
  · intro hs r hr
    apply w667149 α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem w582547 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (w728137 : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, w432456⟩ := w154681 α a b c hsum w728137
  have ha : a ≠ 0 := by rintro rfl; simp at w728137
  have hb : b ≠ 0 := by rintro rfl; simp at w728137
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (w432456 hs)
  have w159613 := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination w728137)
    rw [hc']; field_simp
  have w916902 : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact w916902
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← w159613, hd]

theorem w637277 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (w728137 : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := w154681 α a b c hsum w728137
  have ha0 : a ≠ 0 := by rintro rfl; simp at w728137
  have w055743 : b ≠ 0 := by rintro rfl; simp at w728137
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ w055743] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination w728137)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem w707282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (w728137 : a * b * c = 1) (w015032 : D a = a * (c - b)) (w271599 : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at w728137
  have hb : b ≠ 0 := by rintro rfl; simp at w728137
  have h := congrArg D w728137
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, w015032, w271599] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem w306688 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (w728137 : a * b * c = 1)
    (w015032 : D a = a * (c - b)) (w271599 : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : w279396 D α a b c :=
  have w559697 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := w637277 α a b c hsum w728137 hs
    exact halg h1 h2 h3
  { sum := hsum, prod := w728137, dX := w015032, w492105 := w271599, gen := hgen, free := w559697,
    deg := w582547 α a b c hsum w728137 w559697 hgen }

open Polynomial in
theorem w945560 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : w624042 D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have w795580 : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at w795580
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem w009878 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : w624042 D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, w279396 D α (w634286 x y j) (w634286 x y (j + 1)) (w634286 x y (j + 2)) := by
  obtain ⟨hx, hy, w215061⟩ := w945560 hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have w728137 : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, w215061, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have w492105 : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have w517678 := w707282 D _ _ _ w728137 dX w492105
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have w704880 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set w465394 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have w716559 : y ∈ w465394 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have w512847 : x ^ 2 / y ∈ w465394 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ w465394 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem w716559 w512847
    have w713276 : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ w465394 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff w713276]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem w716559 2) w716559)
        (sub_mem hx2 (mul_mem (w465394.algebraMap_mem α) w716559))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact w716559
  have w466768 : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set w926895 := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ w926895 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have w304552 : -y / x ∈ w926895 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ w926895 := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem w304552 hm1
    have w713276 : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ w926895 := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff w713276, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 w304552)
        (sub_mem (pow_mem w304552 2) (mul_mem (w926895.algebraMap_mem α) w304552))
    have w716559 : y ∈ w926895 := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem w304552) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact w716559
  have w917188 : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have w304552 : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem w304552)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have w713276 : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have w716559 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff w713276]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact w716559
  have t0 : w279396 D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    w306688 D α _ _ _ hsum w728137 dX w492105 w704880 fun _ h _ => hY h
  have t1 : w279396 D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    w306688 D α _ _ _ (by linear_combination hsum) (by linear_combination w728137)
      w492105 w517678 w466768 fun h _ _ => hY h
  have t2 : w279396 D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    w306688 D α _ _ _ (by linear_combination hsum) (by linear_combination w728137)
      w517678 dX w917188 fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def w721040 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem w034407 {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (w721040 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (w721040 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem w918006 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem w889146 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : w279396 D α X Y Z) (hα : 1 < ‖α‖) :
    v961944 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (w085686 p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → v961944 (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (w676021 (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have w559697 := ht.free
  have w795580 := ht.deg
  rw [hsY] at hgen w559697 w795580
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have w362322 : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, w559697, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (w721040 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        w085686 p := by
      simp [w085686]
    rw [← h]
    exact w034407 _ m
  · show ‖MvPolynomial.constantCoeff (w085686 p)‖ < 1
    simp [w085686]
  · rw [w918006]
    simp [w085686]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, w362322]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [w085686, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [w795580]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [w085686, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have w419773 : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have w984677 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := w559697.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (w721040 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, w984677⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = w676021 (α⁻¹ ^ 3) a := by
        simp [w676021]
      rw [← h]
      exact w034407 _ m
    · have h : MvPolynomial.constantCoeff (w676021 (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [w676021]
      show ‖MvPolynomial.constantCoeff (w676021 (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) w984677)).trans_lt hca
    · rw [w918006]
      simp [w676021]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ w419773
      simp only [w676021, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * w362322 -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, w795580]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ w419773, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero w419773) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [w676021, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.w492105, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have w694113 : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have w033666 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -w694113 + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at w033666
      exact hA w033666.symm
    have w512847 : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination w033666
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [w512847]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at w795580
    norm_num at w795580

theorem w513239 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem w389456 {γ : Γ} (hl : w553964 γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [w513239 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (w553964 γ, -w875373 γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w491839 {γ : Γ} (ho : w875373 γ = 0) (hl : w553964 γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [w513239 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (w553964 γ, -w875373 γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem w567079 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => w389456 ?_,
    fun ht => w491839 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem w590895 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : w279396 D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.w492105] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem w547131 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : w279396 D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : w289150 l D (X / Y) (α⁻¹ ^ 3), H.tov930451.w077896 (Z / algebraMap (PadicAlgCl p) F α) → H.w783729) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : w289150 l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.tov930451.w077896 (Z / algebraMap (PadicAlgCl p) F α) → H.w783729 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have w588624 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := w590895 ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((w567079 H.tov930451 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have w419773 : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := w567079 H.tov930451 b ρ
    have w441784 : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [w441784, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.w290733 b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem w542397 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have w308160 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have w239942 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one w308160 (max_lt hA one_pos)
  have w143865 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero w143865)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem w212248 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    w875373 (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have w062821 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ w062821
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = w553964 (w (algebraMap (PadicAlgCl p) F t)) +
        w875373 (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ w634888 w359668
    have w039680 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) w634888
    have w797740 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) w634888
    have w732630 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at w039680
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : w668408 c 0 σ := ⟨Or.inr rfl, w732630, w359668, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact w039680⟩
      have h1 := hr σ hadm (by simpa using w797740)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have w346004 : 0 < ‖σ‖ := norm_pos_iff.mpr w732630
      have w157548 : c / (c / σ) = σ := by field_simp
      have hadm : w668408 c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc w732630, ?_, ?_⟩
        · rw [norm_div, div_lt_one w346004]; exact w039680
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ w346004]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [w157548] using w797740)
      rw [H.norm] at h1
      simpa [w157548] using h1
  obtain ⟨σ1, w984677, h1b⟩ := w542397 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, w536068, h2b⟩ := w542397 (p := p) ‖σ1‖ h1b
  have w456038 := key σ1 w984677 h1b
  have w475049 := key σ2 (lt_trans w984677 w536068) h2b
  have w986481 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) w984677
  have w463900 : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log w986481 w536068
  have ho : (w875373 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (w875373 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : w875373 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at w456038
  linarith

theorem w083000 (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, w885907, w553964, WithZero.unzero_coe]

theorem w243830 (γ : Γ) : w875373 (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [w875373]
  · rw [w083000 γ h]
    simp [w875373, WithZero.unzero_coe]

theorem w006923 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    w579066 w (p : F) < 1 ∧ (∀ g, w875373 (w579066 w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, w579066 w g = w579066 w (algebraMap (PadicAlgCl p) F c)) ∧
    v090508 p (w579066 w) ((w776185 (v122109 p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), w875373 (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have w417284 := h.w497789 (v122109 p)
  have hw0 : ∀ g, w579066 w g = proj (w (some (some (v122109 p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → w875373 (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      w553964 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact w212248 _ _ _ h.w165781.1 t ht
    · exact w212248 _ _ _ h.w422136.1 t ht
    · exact w212248 _ _ _ (h.w497789 q).1 t ht
  have w789555 : ∀ g g', g ≠ 0 → g' ≠ 0 → w553964 (w (some (some (v122109 p))) g) =
      w553964 (w (some (some (v122109 p))) g') →
      w579066 w g = w579066 w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, w083000 _ ((Valuation.ne_zero_iff _).mpr hg),
      w083000 _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => w243830 _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have w675870 : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (v122109 p))) _ hp0).2
    have w713276 : w (some (some (v122109 p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [w675870, hw0, w083000 _ w713276,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, w038255, w342257⟩ := w417284.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have w846707 : t = 0 := w342257.mpr hg
      simp [hg, w846707]
    · have w846707 : t ≠ 0 := fun h0 => hg (w342257.mp h0)
      apply w789555 _ _ hg ((map_ne_zero _).mpr w846707)
      rw [w038255, (hconst (some (some (v122109 p))) t w846707).2]
  · have hA := w417284.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (v122109 p))) _)
          ≤ proj (w (some (some (v122109 p))) (p : F) *
            max (w (some (some (v122109 p))) g) (w (some (some (v122109 p))) g')) :=
            w093218 (hA.add g g')
        _ = _ := by rw [map_mul, w093218.map_max]
    · simp only [hw0]
      calc proj (w (some (some (v122109 p))) _)
          ≤ proj (w (some (some (v122109 p))) (p : F) *
            (w (some (some (v122109 p))) g * w (some (some (v122109 p))) g')) :=
            w093218 (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (v122109 p))) _)
          ≤ proj (w (some (some (v122109 p))) (p : F) * w (some (some (v122109 p))) (p : F)) :=
            w093218 hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, w875373]
    · exact (hconst d t ht).1


theorem w292470 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem w042332 (r : ℝ) (k : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [w553964]

theorem w047016 (r : ℝ) (k : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [w875373]

theorem w488912 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w553964 (γ * δ) = w553964 γ + w553964 δ := by
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  obtain ⟨r', k', rfl⟩ := w292470 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w042332]

theorem w344491 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  obtain ⟨r', k', rfl⟩ := w292470 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w047016]
  ring

theorem w068435 (γ : Γ) : w553964 γ⁻¹ = -w553964 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [w553964]
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, w042332]

theorem w514496 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : w553964 (γ ^ n) = n * w553964 γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact w042332 0 0
  | succ n ih =>
    rw [pow_succ, w488912 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem w692980 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0) (h2 : w875373 δ = 0) :
    γ < δ ↔ w553964 γ < w553964 δ := by
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  obtain ⟨r', k', rfl⟩ := w292470 δ hδ
  rw [w047016] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [w042332, w042332, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem w001800 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0) (h2 : w875373 δ = 0)
    (h : w553964 γ = w553964 δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  obtain ⟨r', k', rfl⟩ := w292470 δ hδ
  rw [w047016] at h1 h2
  rw [w042332, w042332] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem w077704 (γ : Γ) : w553964 (proj γ) = w553964 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [w553964]
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  simp [proj, w885907, w553964]

theorem w291542 (γ : Γ) : w875373 (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [w875373]
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  simp [proj, w885907, w875373]

theorem w808846 : w553964 (1 : Γ) = 0 := w042332 0 0

theorem w715472 : w875373 (1 : Γ) = 0 := by
  exact w047016 0 0

theorem w897537 (γ : Γ) (hγ : γ ≠ 0) (h : w553964 γ < 0 ∨ (w553964 γ = 0 ∧ 0 < w875373 γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := w292470 γ hγ
  rw [w042332, w047016] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem w840945 (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem w546472 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, w668408 c 0 (ρ n))
    (w890221 : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, w553964 (H.v 0 (ρ n) g) = w553964 (w g) + w875373 (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := w890221 n
    have w713276 : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm w713276))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), w890221 n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, w890221 n]

theorem w297354 {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : w553964 (v y) ≠ w553964 (v u)) :
    w553964 (v (y - u)) = max (w553964 (v y)) (w553964 (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (w692980 _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (w692980 _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem w542754 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, w875373 (v n g) = 0)
    (hk : ∀ n t, w553964 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (w578897 : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, w553964 (v n y) = k * (L / (n + 1)))
    (w713276 : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, w553964 (v n g) = w553964 (w g) + w875373 (w g) * (L / (n + 1))) :
    ∀ t, w553964 (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (w713276 t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using w713276 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact w840945 _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      w553964 (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [w297354 (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have w217079 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff w217079).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine w840945 (w553964 (w (y - algebraMap (PadicAlgCl p) F t))) (w875373 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have w715728 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases w578897 with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt w217079)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases w578897 with rfl | rfl
    · refine w840945 (w553964 (w (y - algebraMap (PadicAlgCl p) F t))) (w875373 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine w840945 (w553964 (w (y - algebraMap (PadicAlgCl p) F t))) (w875373 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff w217079.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine w840945 (w553964 (w (y - algebraMap (PadicAlgCl p) F t))) (w875373 (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have w715728 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases w578897 with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem w897968 {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, w875373 (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, w553964 (v n g) = w553964 (w g) + w875373 (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, w553964 (w g) + w875373 (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (w692980 _ _ h0 one_ne_zero (hr n g) w715472).mp (hlt n)
    rwa [w808846] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply w897537 _ hw
  rcases lt_trichotomy (w553964 (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < w875373 (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(w875373 (w g) : ℝ) * L| / w553964 (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have w509288 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(w875373 (w g) : ℝ) * L| < w553964 (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(w875373 (w g) : ℝ) * L| ≤ (w875373 (w g) : ℝ) * L := neg_abs_le _
    have h4 : (w875373 (w g) : ℝ) * (L / (n + 1)) = (w875373 (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (w875373 (w g) : ℝ) * L / (n + 1) * (n + 1) = (w875373 (w g) : ℝ) * L := by field_simp
    nlinarith

theorem w900005 {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (w458178 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have w631130 : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have w961853 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr w458178
  have w387345 : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl w631130
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr w961853)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v w387345]

theorem w715056 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ : PadicAlgCl p) (h : w668408 c 0 ρ) : w553964 (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.w290733 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem w859651 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, w875373 (v g) = 0)
    (hk : ∀ t, w553964 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (w042980 : w553964 (v zp) = Real.log ‖ρ‖) (w653026 : ‖ρ‖ < 1)
    (w401770 : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (w458178 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    w553964 (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have w083854 : 0 < ‖ρ‖ := norm_pos_iff.mpr w401770
  have w569853 : Real.log ‖ρ‖ < 0 := Real.log_neg w083854 w653026
  have w207459 : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at w042980
    have : w553964 (0 : Γ) = 0 := by simp [w553964]
    linarith
  have w483633 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr w207459
  have w060959 : v zp < 1 := (w692980 _ _ w483633 one_ne_zero (hr _)
      w715472).mpr
    (by rw [w042980, w808846]; exact w569853)
  have w032594 : v (1 + zp) = 1 := v.map_one_add_of_lt w060959
  have w087017 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have w432456 := w900005 v η' _ hη w458178 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have w356054 : w553964 (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [w432456, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, w032594, one_pow, mul_one,
      div_eq_mul_inv, w488912 _ _ hvc (inv_ne_zero w483633), w068435, hk,
          w042980]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, w032594, w087017, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have w823428 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr w458178
  have hsum := congrArg w553964 hs'
  rw [w488912 _ _ hvs w823428, w808846, w356054] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, w032594, w087017, mul_one, mul_one] at this
  rw [this]; exact w060959

theorem w779554 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, w553964 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, w553964 (v n g) = w553964 (w g) + w875373 (w g) * (L / (n + 1))) :
    ∀ t, w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [w553964]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact w840945 (w553964 (w (algebraMap (PadicAlgCl p) F t)))
    (w875373 (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem w843262 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, w553964 (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (w713276 : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (w458178 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    w553964 (w η) = Real.log ‖c‖ := by
  have w432456 := w900005 w η _ hη w458178 heq
  have hs0 : s ≠ 0 := by simpa using w713276 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have w991522 : 1 + s ≠ 0 := by rw [h1s]; exact w713276 _
  have hls : w553964 (w s) = 0 := by simpa using hS 0
  have w016653 : w553964 (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have w613916 : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr w991522
  rw [w432456, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    w488912 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ w613916),
    w488912 _ _ hvc (inv_ne_zero hws), w068435,
    w514496 _ w613916, hC, hls, w016653]
  ring

theorem w344108 {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem w437164 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem w319868 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem w654107 : w553964 (1 : Γ) = 0 :=
  show w553964 ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    w042332 0 0

theorem w379901 : w875373 (1 : Γ) = 0 := by
  have h := w047016 0 0
  rw [neg_zero] at h
  exact h

theorem w672818 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, w875373 (ω g) = 0) (x : F) (h : w553964 (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (w692980 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    w379901 (hr x)).mp hc
  rw [w654107] at h'
  linarith

theorem w139219 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, w875373 (ω g) = 0) (x : F) (h : w553964 (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (w692980 (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    w379901).mpr (by rw [w654107]; exact h)

theorem w737768 {F : Type} [Field F] (w641236 w442321 : Valuation F Γ)
    (hr1 : ∀ g, w875373 (w641236 g) = 0) (w367731 : ∀ g, w875373 (w442321 g) = 0) (x : F)
    (h : w553964 (w641236 x) = w553964 (w442321 x)) : w641236 x = w442321 x := by
  by_cases hx : x = 0
  · simp [hx]
  exact w001800 _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (w367731 x) h

theorem w163395 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (w641236 w442321 : Valuation F Γ)
    (hk : ∀ t, w641236 (algebraMap (PadicAlgCl p) F t) = w442321 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, w641236 (s - algebraMap (PadicAlgCl p) F t) = w442321 (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : w641236 (Polynomial.aeval s P) = w442321 (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem w960924 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (w641236 w442321 : Valuation F Γ)
    (hk : ∀ t, w641236 (algebraMap (PadicAlgCl p) F t) = w442321 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, w641236 (s - algebraMap (PadicAlgCl p) F t) = w442321 (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : w641236 g = w442321 g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, w163395 s w641236 w442321 hk hs r,
    w163395 s w641236 w442321 hk hs q]

def w973810 {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * w973810 a n ^ 2 - w973810 a n ^ 3

theorem w827925 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : w973810 a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem w026071 (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem w062321 {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem w745942 {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (w062321 ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem w214023 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (w745942 ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem w760391 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem w793961 {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (w432456 : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (w973810 a n) ≤ ω η ∧ ω (η - w973810 a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact w026071 _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (w026071 _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -w432456
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [w973810, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := w973810 a n with he
    have w571671 : w973810 a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [w571671]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination w432456
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have w341945 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have w227713 : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (w026071 _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (w227713 η le_rfl) w341945) (w227713 e ih1)

theorem w081537 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, w875373 (ω g) = 0) (x z : F) (hx : w553964 (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have w808970 : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr w808970
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (w553964 (ω z) / w553964 (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, w692980 _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    w808970 (hr _) (hr _), ω.map_pow, w514496 _ hxz]
  have w815254 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : w553964 (ω z) / w553964 (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem w555700 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (w559697 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, w875373 (ω g) = 0) (hk : ∀ t, w553964 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, w553964 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : w553964 (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact w559697 (isAlgebraic_zero)
  have w240261 : w553964 (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := w001800 _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) w379901 (by rw [w240261, w654107])
  have w578897 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    w672818 ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, w578897, ?_, (w139219 ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact w578897 c hc.le

theorem w003581 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (w559697 : Transcendental (PadicAlgCl p) s)
    (w432456 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, w875373 (ω g) = 0) (hk : ∀ t, w553964 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, w553964 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : w553964 (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        w973810 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, w578897, hcs, hη⟩ := w555700 hc w559697 ω hr hk hs he
  obtain ⟨w175063, w874373⟩ := w793961 ω _ η w432456 hη N
  apply w214023 ω w578897 M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using w175063.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using w874373

theorem w433599 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (w559697 : Transcendental (PadicAlgCl p) s)
    (w432456 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (w156763 : w440473 s c η) (w641236 w442321 : Valuation F Γ)
    (hr1 : ∀ g, w875373 (w641236 g) = 0) (w578897 : ∀ t, w553964 (w641236 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, w553964 (w641236 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : w553964 (w641236 η) < 0)
    (w367731 : ∀ g, w875373 (w442321 g) = 0) (w053627 : ∀ t, w553964 (w442321 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (w344415 : ∀ t, w553964 (w442321 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (w441559 : w553964 (w442321 η) < 0) :
    ∀ g, w641236 g = w442321 g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, w641236 (algebraMap (PadicAlgCl p) F t) = w442321 (algebraMap (PadicAlgCl p) F t) :=
    fun t => w737768 w641236 w442321 hr1 w367731 _ (by rw [w578897, w053627])
  have hs : ∀ t, w641236 (s - algebraMap (PadicAlgCl p) F t) = w442321 (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => w737768 w641236 w442321 hr1 w367731 _ (by rw [hs1, w344415])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := w156763 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => w559697 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => w559697 ⟨Q, hQ, h⟩
  have w713276 : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact w713276 hAB
  have w434634 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact w713276 hAB
  have w566702 : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have w961691 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have w007731 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) w961691
  have w873088 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem w007731 (pow_mem (add_mem (one_mem _) w961691) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → w641236 (MvPolynomial.aeval x M) = w442321 (MvPolynomial.aeval x M) := by
    intro M hM w006910
    obtain ⟨w966260, hN1⟩ := w081537 w641236 hr1 η _ he1 w006910
    obtain ⟨N2, hN2⟩ := w081537 w442321 w367731 η _ w441559 w006910
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      w973810 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max w966260 N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply w760391
      intro i
      fin_cases i
      · simpa [hy] using w961691
      · simpa [hy] using w007731
      · simpa [hy] using w827925 _ _ w873088 (max w966260 N2)
    have c1 := w003581 hc w559697 w432456 w641236 hr1 w578897 hs1 he1 M hM (max w966260 N2)
    have c2 := w003581 hc w559697 w432456 w442321 w367731 w053627 w344415 w441559 M hM (max w966260 N2)
    have e1 : w641236 (MvPolynomial.aeval y M) = w641236 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact w641236.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : w442321 (MvPolynomial.aeval y M) = w442321 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact w442321.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact w960924 s w641236 w442321 hk hs _ hyS
  rw [w566702, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB w434634, w163395 s w641236 w442321 hk hs P,
    w163395 s w641236 w442321 hk hs Q]

theorem w811590 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    ∀ d g, w553964 (w d g) = w553964 (w579066 w g) := by
  intro d g
  have hB := w889146 h.w881442 h.w641148
  have w790301 := w889146 h.w772907 h.w641148
  have hα0 : α ≠ 0 := by rintro rfl; have := h.w641148; rw [norm_zero] at this; linarith
  have w966046 : X ≠ 0 := by intro h0; have := h.w881442.prod; rw [h0] at this; simp at this
  have w597482 : Y ≠ 0 := by intro h0; have := h.w881442.prod; rw [h0] at this; simp at this
  have w019127 : Z ≠ 0 := by intro h0; have := h.w881442.prod; rw [h0] at this; simp at this
  have w588624 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.w641148
  have w022898 : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg w022898 he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have w428071 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have w452736 : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have w237831 : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [w428071 n]; exact he1)
  have w601777 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← w428071 n]; exact pow_le_of_le_one (norm_nonneg _) (w237831 n).le (Nat.succ_ne_zero n)
  have w586002 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (w428071 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ w022898 he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have w376377 : ∀ n, w668408 (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, w452736 n, w237831 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (w601777 n)⟩
  have w322458 : ∀ n, w668408 (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, w452736 n, w237831 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (w452736 n)⟩
  have w015943 : ∀ n, w668408 (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (w452736 n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (w452736 n))]; exact lt_of_lt_of_le hc3 (w601777 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (w452736 n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [w237831 n]
  have w129223 := w546472 w156639 true (w none) h.w165781.1 π _ hL w376377
    (fun n => by simpa using w586002 n)
  have w988487 := fun q => w546472 (w776185 q) true (w (some (some q))) (h.w497789 q).1 π _ hL
    w322458 (fun n => by simpa using w586002 n)
  have w974970 := w546472 w285021 false (w (some none)) h.w422136.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL w015943 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact w586002 n)
  have w559697 := hB.1.free
  have w713276 : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply w559697; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have w458178 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero w019127 w588624
  have w432456 : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [w085686, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, w553964 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, w553964 (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨w779554 (fun n => w156639.v 0 (π n)) _ _ hL (fun n t => w156639.norm 0 (π n)
        t) w129223,
        w542754 (fun n => w156639.v 0 (π n)) _ _ hL (fun n g => w156639.real 0 (π n) g)
          (fun n t => w156639.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (w715056 w156639.tov930451 (π n) (w376377 n)).trans
                         (w586002 n))
          w713276 w129223, ?_⟩
      obtain ⟨N, hN⟩ := w129223 _ w458178
      exact w897968 (fun n => w156639.v 0 (π n)) _ _ hL (fun n g => w156639.real 0 (π n) g) _
        w458178 N hN (fun n => h.w140267.small 0 (π n) (w376377 n))
    · have w816854 := w790301.1.root
      simp only [w085686, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at w816854
      rw [← h.w733527, ← map_pow] at w816854
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero w597482 w588624
      have hsum := h.w881442.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.w733527]; exact w437164 X Y Z α w966046 w597482 w588624 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.w733527]; exact w319868 X Y Z α w966046 w588624 hsum
      have w660186 := fun n : ℕ => w859651 (w285021.v 0 (α⁻¹ ^ 3 / π n)) (w285021.real 0 _)
        (w285021.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (w715056 w285021.tov930451 _ (w015943 n)) (w015943 n).2.2.1 (w015943 n).2.1 hc0
        (h.w515522.small 0 _ (w015943 n)) hY' w816854 hs hζ
      have hy : ∀ n : ℕ, w553964 (w285021.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(w660186 n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (w452736
            n)),
          w586002]
        ring
      refine ⟨w779554 (fun n => w285021.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => w285021.norm 0 _ t) w974970,
        w542754 (fun n => w285021.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => w285021.real 0 _
            g)
          (fun n t => w285021.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy w713276 w974970, ?_⟩
      obtain ⟨N, hN⟩ := w974970 _ w458178
      exact w897968 (fun n => w285021.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => w285021.real
          0 _ g) _
        w458178 N hN (fun n => (w660186 n).2)
    · have hy : ∀ n : ℕ, w553964 ((w776185 q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (w715056 (w776185 q).tov930451 (π n) (w322458 n)).trans (w586002 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact w713276 _
      have hS := w542754 (fun n => (w776185 q).v 0 (π n)) _ _ hL
        (fun n g => (w776185 q).real 0 (π n) g) (fun n t => (w776185 q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (w988487 q)
      refine ⟨w779554 (fun n => (w776185 q).v 0 (π n)) _ _ hL (fun n t => (w776185 q).norm 0 (π
          n) t)
        (w988487 q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, w344108 _ _ (w537716 q)]
      · obtain ⟨N, hN⟩ := w988487 q _ w458178
        exact w897968 (fun n => (w776185 q).v 0 (π n)) _ _ hL (fun n g => (w776185 q).real 0 (π
            n) g) _
          w458178 N hN (fun n => (h.w878824 q).small 0 (π n) (w322458 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, w875373 ((w d).map proj w093218 g) = 0) ∧
      (∀ t, w553964 ((w d).map proj w093218 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, w553964 ((w d).map proj w093218 (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      w553964 ((w d).map proj w093218 (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact w291542 _,
      fun t => by rw [Valuation.map_apply, w077704]; exact hC t,
      fun t => by rw [Valuation.map_apply, w077704]; exact hS t, ?_⟩
    rw [Valuation.map_apply, w077704,
      w843262 (w d) _ _ _ hc0 hC hS w713276 hE w458178 w432456]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, w560602⟩ := nice d
  obtain ⟨w747348, w583709, w462446, w810668⟩ := nice (some (some (v122109 p)))
  have e := congrArg w553964 (w433599 hc w559697 w432456 h.w174450 _ _ a1 a2 a3 w560602 w747348 w583709 w462446 w810668 g)
  rw [Valuation.map_apply, Valuation.map_apply, w077704, w077704] at e
  rw [show w579066 w g = proj (w (some (some (v122109 p))) g) from rfl, w077704]
  exact e

def w484954 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w812280 (r : ℝ) : w553964 (w484954 r) = r := by
  simp [w553964, w484954]

theorem w968464 (r : ℝ) : w484954 r ≠ 0 := WithZero.coe_ne_zero

theorem w212962 {a : Γ} (ha : a ≠ 0) (h : w875373 a = 0) :
    a = w484954 (w553964 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [w875373, w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold w484954
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem w853544 {r s : ℝ} : w484954 r ≤ w484954 s ↔ r ≤ s := by
  unfold w484954
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem w918357 {r s : ℝ} : w484954 r < w484954 s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, w853544]

theorem w067695 : w484954 0 = 1 := rfl

theorem w200929 {a : Γ} (ha : a ≠ 0) : proj a = w484954 (w553964 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, w885907, w553964, w484954]

theorem w995203 (a : Γ) : w553964 (proj a) = w553964 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [w200929 ha, w812280]

theorem w153065 (a : Γ) : w875373 (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [w875373]
  · rw [w200929 ha]; simp [w875373, w484954]

theorem w891467 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have w143865 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero w143865)]; exact_mod_cast w143865)
  have w974173 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, w974173]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow w143865] at w974173
    exact hpn w974173.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem w234281 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    w668408 (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem w414409 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (w088828 : ∀ g, w875373 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = w484954 (Real.log ‖t‖) := by
  rw [← hlg t]
  exact w212962 ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (w088828 _)

theorem w219473 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (w088828 : ∀ g, w875373 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [w414409 w088828 hlg hs, w414409 w088828 hlg ht, w853544]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem w334400 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : w289150 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, w668408 (0 : PadicAlgCl p) 0 ρ → w553964 (H.v 0 ρ g) ≤ B) : w553964 (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (w875373 (W g) : ℝ)
  set ε : ℝ := (w553964 (W g) - B) / (|k| + 1) with w657258
  have w578897 : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) w578897
  obtain ⟨ρ, w401770, w653026, hρr⟩ := w891467 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : w668408 (0 : PadicAlgCl p) 0 ρ := w234281 w401770 w653026
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 w401770) w653026
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 w401770)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < w553964 (W g) - B := by
    rw [w657258, mul_div_assoc', div_lt_iff₀ w578897]
    nlinarith [abs_nonneg k]
  linarith

theorem w074900 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : w289150 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, w668408 (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ w553964 (H.v 0 ρ g)) :
    B ≤ w553964 (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (w875373 (W g) : ℝ)
  set ε : ℝ := (B - w553964 (W g)) / (|k - N| + 1) with w657258
  have w578897 : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) w578897
  obtain ⟨ρ, w401770, w653026, hρr⟩ := w891467 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : w668408 (0 : PadicAlgCl p) 0 ρ := w234281 w401770 w653026
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 w401770) w653026
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 w401770)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - w553964 (W g) := by
    rw [w657258, mul_div_assoc', div_lt_iff₀ w578897]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem w830934 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : w289150 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, w875373 (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    w553964 (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [w553964]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, w401770, w653026, hρr⟩ := w891467 p r hr1
  have he := hr ρ (w234281 w401770 w653026) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem w396281 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : w289150 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    w553964 (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have w713276 : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have w525928 : ∀ ρ, w668408 (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.w290733 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have w694965 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq w694965] at h1
    exact h1
  apply le_antisymm
  · apply w334400 hG w713276
    intro ρ hρ
    have w088828 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have w706942 : H.v 0 ρ z ≤ 1 := by
      rw [w525928 ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact w219473 w088828 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' w706942 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact w219473 w088828 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [w212962 ((Valuation.ne_zero_iff _).2 w713276) (w088828 _),
      w414409 w088828 hlg hc1, w853544] at hle
    exact hle
  · apply w074900 hG w713276 n1
    intro ρ hρ
    have w088828 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have w401770 : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 w401770
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.w290733 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have w639332 : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, w639332]
      exact mul_ne_zero hc1 (pow_ne_zero _ w401770)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [w639332] at hle
    rw [w212962 ((Valuation.ne_zero_iff _).2 w713276) (w088828 (Polynomial.aeval z P)),
      w414409 w088828 hlg (mul_ne_zero hc1 (pow_ne_zero _ w401770)),
      w853544] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 w401770)), Real.log_pow] at hle
    exact hle

theorem w230195 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : w289150 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, w668408 (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    w553964 (W η) ≤ Real.log ‖c‖ := by
  apply w334400 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [w414409 (H.real 0 ρ) (H.norm 0 ρ) hc,
    w212962 ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    w853544] at h1
  exact h1

theorem w316495 {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : v090508 p u δ) (h : ∀ g, proj (u g) = w' g) : v090508 p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← w093218.map_max, ← map_mul]
    exact w093218 (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact w093218 (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact w093218 hu.prime

theorem w208296 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (w088828 : ∀ g, w875373 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (w101753 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = w484954 (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ v807956 z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact w219473 w088828 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have w681963 : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have w670538 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have w031107 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have w783849 : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [w783849, MvPolynomial.aeval_zero]
    rfl
  have w992234 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, w031107]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have w492388 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← w670538]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, w992234⟩
    rw [w101753 B' n1 hn1 hmax, ← w067695, w853544]
    apply Real.log_nonneg
    have := hmax 0 w992234
    rw [w031107, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, w681963]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have w766735 : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have w660186 : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' w766735 le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact w660186)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le w492388)]
    exact w492388
  have w068587 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro w918091
    rw [w918091, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ w068587]
    _ ≤ 1 := hA1


theorem w291372 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) (hU : v903803) :
    ∀ d, ∃ φ : F, ∀ g, w579066 w (w098721 w156639 w285021 w776185 d g - (w776185 (v122109 p)).δ 0 g - φ * D g) ≤
      w579066 w (p : F) * w579066 w g := by
  intro d
  have hBt := w889146 h.w881442 h.w641148
  have w553300 := hBt.2.1 (rep (v122109 p)) (w537716 _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have w378007 := w006923 h
  have hE := w811590 h
  have hG := (h.w497789 (v122109 p)).1
  have w547309 : ∀ g, w579066 w g = proj (w (some (some (v122109 p))) g) := fun g => rfl
  have w088828 : ∀ g, w875373 (w579066 w g) = 0 := w378007.2.1
  have w116966 := w830934 hG (w378007.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, w553964 (w579066 w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [w547309, w995203, w116966]
  have hz := w553300.free
  have w731111 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      w579066 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) P) =
        w484954 (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have w713276 : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [w212962 ((Valuation.ne_zero_iff _).2 w713276) (w088828 _), w547309, w995203,
      w396281 hG hz P n1 hn1 hmax]
  have w685657 : ∀ P : Polynomial (PadicAlgCl p),
      w579066 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) P) =
        P.support.sup fun n => w579066 w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [w731111 P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← w414409 w088828 hlg hc1]
      exact Finset.le_sup (f := fun n => w579066 w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← w414409 w088828 hlg hc1]
      exact w219473 w088828 hlg (hmax n hn)
  have w922698 : w579066 w (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) ≤ 1 := by
    have h1 := w731111 Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      w067695] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.w641148
    rw [norm_zero] at this
    linarith
  have w552470 := h.w881442.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at w552470
  have w512847 : Z ≠ 0 := by
    rintro rfl
    simp at w552470
  have w588624 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have w458178 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero w512847 w588624
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have w036682 : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.w881442.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at w552470
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right w552470
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff w588624, sub_mul, div_mul_cancel₀ _ w588624, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have w573381 : ∀ ρ, w668408 (0 : PadicAlgCl p) 0 ρ →
      (w776185 (v122109 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (w776185 (v122109 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have w278936 := (w776185 (v122109 p)).real 0 ρ
    have w337364 := (w776185 (v122109 p)).norm 0 ρ
    have w401770 : ρ ≠ 0 := hρ.2.1
    have h1 := (w776185 (v122109 p)).w290733 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have w694965 : (w776185 (v122109 p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 w401770)
    rw [map_div₀, div_eq_one_iff_eq w694965] at h1
    have w147078 : (w776185 (v122109 p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) < 1 := by
      rw [h1, w414409 w278936 w337364 w401770, ← w067695, w918357]
      exact Real.log_neg (norm_pos_iff.2 w401770) hρ.2.2.1
    have ha0 : rep (v122109 p) ≠ 0 := norm_ne_zero_iff.1 (by rw [w537716]; exact one_ne_zero)
    have w350689 : (w776185 (v122109 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (v122109 p))) = 1 := by
      rw [w414409 w278936 w337364 ha0, w537716, Real.log_one, w067695]
    have hs : (w776185 (v122109 p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((w776185 (v122109 p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p)))
        (y := algebraMap (PadicAlgCl p) F (rep (v122109 p))) (by rw [w350689]; exact w147078)
      rw [sub_add_cancel, w350689] at h3
      exact h3
    have w027006 : (w776185 (v122109 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.w878824 (v122109 p)).small 0 ρ hρ
    have w087017 : (w776185 (v122109 p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ w027006
    have h1s : (w776185 (v122109 p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((w776185 (v122109 p)).v 0 ρ)) w036682
    rw [map_mul, map_mul, map_pow, hs, w087017, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have w110318 : w579066 w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have w387345 := w230195 hG w458178 hc0 w573381
    rw [w212962 ((Valuation.ne_zero_iff _).2 w458178) (w088828 _), w547309, w995203,
      ← w067695, w918357]
    refine w387345.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.w641148) (by norm_num)
  have w424751 : ∀ d' g, proj (w d' g) = w579066 w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [w200929 ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← w212962 ((Valuation.ne_zero_iff _).2 hg) (w088828 g)]
  have w339732 : v090508 p (w579066 w) (w098721 w156639 w285021 w776185 d) := by
    rcases d with _ | _ | q
    · exact w316495 h.w165781.2.1 (w424751 none)
    · exact w316495 h.w422136.2.1 (w424751 (some none))
    · exact w316495 (h.w497789 q).2.1 (w424751 (some (some q)))
  have w763468 : ∀ t : PadicAlgCl p, (w776185 (v122109 p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      w098721 w156639 w285021 w776185 d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((w776185 (v122109 p)).w220534 0 t).trans (w156639.w220534 0 t).symm
    · exact ((w776185 (v122109 p)).w220534 0 t).trans (w285021.w220534 0 t).symm
    · exact ((w776185 (v122109 p)).w220534 0 t).trans ((w776185 q).w220534 0 t).symm
  exact hU p F D _ _ _ (w579066 w) ((w776185 (v122109 p)).δ 0) (w098721 w156639 w285021 w776185 d) w553300 (h.w842797 (v122109 p)) hDz
    w088828 hlg w685657 (w208296 w088828 hlg w731111 w922698 w110318) w378007.2.2.2.1 w339732 w763468

theorem w739160 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (w974190 : w875373 a = 0)
    (w557745 : w875373 b = 0) : a ≤ b ↔ w553964 a ≤ w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w875373, w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at w974190 w557745 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [w974190, w557745]⟩

theorem w152285 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (w974190 : w875373 a = 0)
    (w557745 : w875373 b = 0) : a < b ↔ w553964 a < w553964 b := by
  rw [← not_le, ← not_le, w739160 b a hb ha w557745 w974190]

theorem w451788 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  constructor <;> simp [w553964, w875373, ← WithZero.coe_one, WithZero.unzero_coe]

theorem w077262 (γ : Γ) (h : γ ≠ 0) :
    w553964 (proj γ) = w553964 γ ∧ w875373 (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, w885907, w553964, w875373, WithZero.unzero_coe]

theorem w626096 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have w308160 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have w239942 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one w308160 (max_lt hA one_pos)
  have w143865 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero w143865)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem w847922 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : w289150 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, w668408 0 0 σ ∧ |w553964 (H.v 0 σ f) - w553964 (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (w875373 (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, w634888, w359668⟩ := w626096 (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have w346004 : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) w634888)
  have w732630 : σ ≠ 0 := norm_pos_iff.mp w346004
  have hadm : w668408 (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, w732630, w359668, by simpa using w346004⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) w634888)
  simp only [↓reduceIte] at h1
  rw [h1]
  have w823810 : Real.log ‖σ‖ < 0 := Real.log_neg w346004 w359668
  have w502370 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt w346004]
    exact lt_of_le_of_lt (le_max_right _ _) w634888
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg w823810]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : w553964 (w f) + m * Real.log ‖σ‖ - w553964 (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem w526402 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : w289150 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, w668408 0 0 σ → w553964 (H.v 0 σ f) ≤ L) : w553964 (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := w847922 H w hw f hf (w553964 (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem w091594 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : w289150 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, w668408 0 0 σ → L ≤ w553964 (H.v 0 σ f)) : L ≤ w553964 (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := w847922 H w hw f hf (L - w553964 (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem w699742 (γ : Γ) (h0 : γ ≠ 0) (ho : w875373 γ = 0) :
    (γ ≤ 1 ↔ w553964 γ ≤ 0) ∧ (γ < 1 ↔ w553964 γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ w553964 γ) := by
  obtain ⟨l1, w802905⟩ := w451788
  refine ⟨?_, ?_, ?_⟩
  · rw [w739160 γ 1 h0 one_ne_zero ho w802905, l1]
  · rw [w152285 γ 1 h0 one_ne_zero ho w802905, l1]
  · rw [w739160 1 γ one_ne_zero h0 w802905 ho, l1]

theorem w975614 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : w289150 l D z 0) (σ : PadicAlgCl p)
    (hσ : w668408 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.w290733 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have w732630 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have w961853 : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr w732630
  rw [map_div₀, div_eq_one_iff_eq w961853] at hg
  rw [hg, (w699742 _ w961853 (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem w842706 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem w616790 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact w842706 V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem w710934 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine w842706 V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem w696717 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem w816237 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : w279396 D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem w599929 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      w579066 w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have w350689 : ‖rep (v122109 p)‖ = 1 := w537716 _
  have w559697 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (v122109 p))) :=
    ((w889146 h.w881442 h.w641148).2.1 _ w350689).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.w641148
    simp at this
    linarith
  have he := w816237 h.w881442 hα0
  have w356054 := fun σ (hσ : w668408 0 0 σ) => (h.w878824 (v122109 p)).small 0 σ hσ
  have hG : (w776185 (v122109 p)).Germ true (w (some (some (v122109 p)))) := (h.w497789 (v122109 p)).1
  have w156763 := h.w842797 (v122109 p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.w881442.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (v122109 p) with ha
  set w617143 := X / Y - algebraMap (PadicAlgCl p) F a with w922698
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := w776185 (v122109 p) with hH
  set w247127 := w (some (some (v122109 p))) with hw1
  have hW : ∀ f, w579066 w f = proj (w247127 f) := fun f => rfl
  have w022453 : ∀ f, f ≠ 0 → (w579066 w f ≤ 1 ↔ w553964 (w247127 f) ≤ 0) ∧ (w579066 w f < 1 ↔ w553964 (w247127 f) < 0) ∧
      (1 ≤ w579066 w f ↔ 0 ≤ w553964 (w247127 f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := w077262 _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact w699742 _ h3 h2
  have w725950 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ w553964 (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ w553964 (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ w553964 (H.v 0 σ f)) :=
    fun σ f hf => w699742 _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, w668408 0 0 σ → H.v 0 σ f ≤ 1) → w579066 w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(w022453 f h0).1]
    exact w526402 H w247127 hG f h0 0 (fun σ hσ => ((w725950 σ f h0).1).mp (hf σ hσ))
  have w112245 : ∀ f, f ≠ 0 → (∀ σ, w668408 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ w579066 w f := by
    intro f h0 hf
    rw [(w022453 f h0).2.2]
    exact w091594 H w247127 hG f h0 0 (fun σ hσ => ((w725950 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → w579066 w f < 1 → ∃ σ, w668408 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(w022453 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := w847922 H w247127 hG f h0 (-(w553964 (w247127 f))) (by linarith)
    refine ⟨σ, hσ, (w725950 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, w668408 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(w725950 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have w606292 : ∀ σ, w668408 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(w725950 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have w292249 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w579066 w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have w643443 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w579066 w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(w022453 _ ne).2.1]
    have h1 := w526402 H w247127 hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have w483633 : ∀ σ, w668408 0 0 σ → H.v 0 σ w617143 < 1 := w975614 H
  have w937041 : w579066 w w617143 ≤ 1 := hle _ (fun σ hσ => (w483633 σ hσ).le)
  have w785794 : w579066 w η ≤ 1 := hle _ (fun σ hσ => (w356054 σ hσ).le)
  have hvs : ∀ σ, w668408 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = w617143 + algebraMap (PadicAlgCl p) F a := by rw [w922698]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [w606292 σ hσ a w350689]; exact w483633 σ hσ),
      w606292 σ hσ a w350689]
  have hWs : w579066 w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (w112245 _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨w118748, w634888, w359668⟩ := w626096 (p := p) 0 one_pos
  have w732630 : w668408 (0 : PadicAlgCl p) 0 w118748 :=
    ⟨Or.inr rfl, norm_pos_iff.mp w634888, w359668, by simpa using w634888⟩
  have w500062 : w579066 w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have w387727 : w579066 w η = 1 := le_antisymm w785794 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.w641148) (by norm_num)
    have h1 : w579066 w (1 - η) < 1 := by
      have h2 : w579066 w (1 - η) ^ 2 = w579066 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          w579066 w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (w579066 w) he
        simpa only [map_mul, map_pow, w387727, hWs, one_mul, mul_one] using h5
      have hr : w579066 w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ w579066 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact w643443 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have w713276 : 1 - η ≠ 0 := by
      intro h0
      have h4 := w356054 w118748 w732630
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ w713276 h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (w356054 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![w617143, algebraMap (PadicAlgCl p) F 0 / w617143, η] : Fin 3 → F) = ![w617143, 0, η] := by
    simp
  have w695075 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V w617143 ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![w617143, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V w617143) (V η) := by
    intro V hc hz w018422 M hM
    have h1 := w696717 V hc ![w617143, 0, η] (fun _ => 0) M hM (max (V w617143) (V η))
      (w616790 V _ _ (max_le hz w018422) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have w452822 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → w579066 w (MvPolynomial.aeval ![w617143, 0, η] M) = 1 := by
    intro M hM h0
    have w573381 : ∀ σ, w668408 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![w617143, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := w695075 (H.v 0 σ) (hvc σ hσ) (w483633 σ hσ).le (w356054 σ hσ).le M hM
      rw [← w606292 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [w606292 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (w483633 σ hσ) (w356054 σ hσ))
    have w713276 : MvPolynomial.aeval ![w617143, 0, η] M ≠ 0 := by
      intro w918091
      have h2 := w573381 w118748 w732630
      rw [w918091, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (w573381 σ hσ).le)) (w112245 _ w713276 (fun σ hσ => (w573381 σ hσ).ge))
  have w525367 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      w579066 w (MvPolynomial.aeval ![w617143, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := w695075 (w579066 w) w292249 w937041 w785794 M hM
    calc w579066 w (MvPolynomial.aeval ![w617143, 0, η] M)
        = w579066 w ((MvPolynomial.aeval ![w617143, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le w937041 w785794)) (w292249 _ (hM 0))
  have w039337 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      w579066 w (MvPolynomial.aeval ![w617143, 0, η] M - MvPolynomial.aeval ![w617143, 0, 0] M) ≤ w579066 w η :=
    fun M hM => w696717 (w579066 w) w292249 _ _ M hM _ (w710934 (w579066 w) w617143 η w937041 w785794)
  have w724196 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![w617143, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have w573381 : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![w617143, 0, 0] := by
      funext i
      fin_cases i <;> simp [w922698]
    rw [h1, w573381]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval w617143 R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [w922698]
  obtain ⟨P, Q, -, hP0, w307765, hu, hu'⟩ := w156763
  unfold v807956 at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', w632791, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval w617143 P ≠ 0 := fun h0 => w559697 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval w617143 Q ≠ 0 := fun h0 => w559697 ⟨Q, w307765, h0⟩
  have w173605 := w452822 B hB hB0
  have w892305 := w452822 B' hB' w632791
  have w753522 : MvPolynomial.aeval ![w617143, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w173605
    exact zero_ne_one w173605
  have w527015 : w579066 w (g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P) = 1 := by
    have h1 : w579066 w (g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P) ≤ 1 := by
      rw [hu, map_div₀, w173605, div_one]
      exact w525367 A hA
    have h2 : w579066 w (Polynomial.aeval w617143 P / (g * Polynomial.aeval w617143 Q)) ≤ 1 := by
      rw [hu', map_div₀, w892305, div_one]
      exact w525367 A' hA'
    have h3 : g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P *
        (Polynomial.aeval w617143 P / (g * Polynomial.aeval w617143 Q)) = 1 := by
      field_simp
    have h4 := congrArg (w579066 w) h3
    rw [map_mul, map_one] at h4
    by_contra w713276
    have h5 : w579066 w (g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P) < 1 := lt_of_le_of_ne h1 w713276
    have w911673 : w579066 w (g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P) *
        w579066 w (Polynomial.aeval w617143 P / (g * Polynomial.aeval w617143 Q)) < 1 :=
      calc _ ≤ w579066 w (g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at w911673
    exact lt_irrefl _ w911673
  have w712313 : w579066 w (MvPolynomial.aeval ![w617143, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![w617143, 0, η] A =
        g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P * MvPolynomial.aeval ![w617143, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, w527015, w173605, one_mul]
  have w569935 := lt_of_le_of_lt (w039337 A hA) w500062
  have w493937 := lt_of_le_of_lt (w039337 B hB) w500062
  have w508749 : w579066 w (MvPolynomial.aeval ![w617143, 0, 0] A) = 1 := by
    rw [← w712313]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, w712313]
    exact w569935
  have w530880 : w579066 w (MvPolynomial.aeval ![w617143, 0, 0] B) = 1 := by
    rw [← w173605]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, w173605]
    exact w493937
  have w316850 : MvPolynomial.aeval ![w617143, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w508749
    exact zero_ne_one w508749
  have w236262 : MvPolynomial.aeval ![w617143, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w530880
    exact zero_ne_one w530880
  obtain ⟨w849025, w129952⟩ : ∃ x, x = MvPolynomial.aeval ![w617143, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, w374189⟩ : ∃ x, x = MvPolynomial.aeval ![w617143, 0, η] B := ⟨_, rfl⟩
  obtain ⟨w160042, w671926⟩ : ∃ x, x = MvPolynomial.aeval ![w617143, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨w858269, w632791⟩ : ∃ x, x = MvPolynomial.aeval ![w617143, 0, 0] B := ⟨_, rfl⟩
  rw [← w129952, ← w374189] at hu
  rw [← w374189] at w173605 w753522
  rw [← w671926] at w508749 w316850
  rw [← w632791] at w530880 w236262
  rw [← w129952, ← w671926] at w569935
  rw [← w374189, ← w632791] at w493937
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, w724196, ← w671926, map_zero] at h1
    exact mul_ne_zero hPz w316850 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, w724196, ← w632791, map_zero] at h1
    exact mul_ne_zero hQz w236262 h1
  · rw [map_mul, map_mul, hcomp, hcomp, w724196, w724196, ← w671926, ← w632791]
    have key : g * (Polynomial.aeval w617143 Q * w858269) / (Polynomial.aeval w617143 P * w160042) - 1 =
        ((w849025 - w160042) * w858269 - w160042 * (EB - w858269)) / (EB * w160042) := by
      have h1 : g * (Polynomial.aeval w617143 Q * w858269) / (Polynomial.aeval w617143 P * w160042) =
          g * Polynomial.aeval w617143 Q / Polynomial.aeval w617143 P * w858269 / w160042 := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, w173605, w508749, mul_one, div_one]
    calc w579066 w ((w849025 - w160042) * w858269 - w160042 * (EB - w858269))
        ≤ max (w579066 w ((w849025 - w160042) * w858269)) (w579066 w (w160042 * (EB - w858269))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, w530880, w508749, mul_one, one_mul]
        exact max_lt w569935 w493937

theorem w430198 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem w558577 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w553964 (γ * δ) = w553964 γ + w553964 δ ∧ w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem w900493 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ w553964 γ < w553964 δ ∨ (w553964 γ = w553964 δ ∧ w875373 δ < w875373 γ) := by
  rw [w430198 γ hγ, w430198 δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← w430198 γ hγ, ← w430198 δ hδ]

theorem w080336 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  simp only [w553964, w875373, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem w754105 (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ w553964 γ < 0 ∨ (w553964 γ = 0 ∧ 0 < w875373 γ) := by
  rw [w900493 γ 1 hγ one_ne_zero, w080336.1, w080336.2]

theorem w120233 (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < w553964 γ ∨ (w553964 γ = 0 ∧ w875373 γ < 0) := by
  rw [w900493 1 γ one_ne_zero hγ, w080336.1, w080336.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem w551509 {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem w854961 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, w668408 c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      w553964 (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    w553964 (w g) = A ∧ w875373 (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, w668408 c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t w038255 w342257
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) w038255
    have w846707 : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, w846707, w342257, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr w846707)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 w846707, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr w846707)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left w342257 (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, w206190, h12⟩ := w551509 (p := p) _ hM
  obtain ⟨t2, h21, w209487⟩ := w551509 (p := p) _ (max_lt hM h12)
  have w594988 : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have w683721 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨w288486, hA1, hn1⟩ := key t1 w206190 h12
  obtain ⟨w468430, hA2, hn2⟩ := key t2 w594988 w209487
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) w206190
  have w304552 : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) w594988
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) w206190
  have w367731 : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) w594988
  have e1 := hA w288486 hA1 (hn1 ▸ hm1)
  have e2 := hA w468430 hA2 (hn2 ▸ w304552)
  have f1 := hρ w288486 hA1 (hn1 ▸ hr1)
  have f2 := hρ w468430 hA2 (hn2 ▸ w367731)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) w206190
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos w683721
  have w868228 : ((B : ℝ) - w875373 (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp w868228 with h | h
  · have hB : (w875373 (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem w038926 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : v930451 D z c) (ρ : PadicAlgCl p)
    (hA : w668408 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.w290733 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem w253257 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : v930451 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [w900493 _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem w739595 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      w875373 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := w854961 H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem w171342 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : w289150 l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    w875373 (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (w854961 H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, w038926 H.tov930451 ρ hA, H.norm]
    · simp
    · rw [w038926 H.tov930451 ρ hA]
      exact w253257 H.tov930451 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (w854961 H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [w038926 H.tov930451 ρ hA]
      exact w253257 H.tov930451 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem w925746 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : w289150 l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : w553964 (w z) = Real.log ‖c‖ ∧ w875373 (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine w854961 H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [w038926 H.tov930451 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def w447534 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (w626337 p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem w848030 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : w626337 p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := w537716 q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem w000485 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : w626337 p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := w836739 p)).mp h

theorem w487227 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : w626337 p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => w000485 r q q' hq hq'

theorem w618686 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (w447534 r)).Finite ∧ ∑ᶠ d, w447534 r d = 0 := by
  have w660186 : (Function.support fun q : w626337 p => w447534 r (some (some q))).Finite := by
    refine (w487227 r).subset ?_
    intro q hq
    simp only [Function.mem_support, w447534, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (w626337 p) => w447534 r (some o)).Finite := by
    refine ((w660186.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have w264725 : (Function.support (w447534 r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨w264725, ?_⟩
  rw [finsum_option (f := w447534 r) hmid,
    finsum_option (f := fun o => w447534 r (some o)) w660186]
  have hq : (∑ᶠ q : w626337 p, w447534 r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : w626337 p := Quotient.mk (w836739 p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := w836739 p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [w447534, h0]
      · intro q hq
        simp only [w447534]
        exact ite_eq_right_iff.mpr fun h' => (hq (w000485 r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [w447534]
      exact ite_eq_right_iff.mpr fun h' => (hr (w848030 r q h')).elim
  rw [hq]
  simp only [w447534]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem w050396 {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (w512847 : Z ≠ 0) (w042980 : zp = Z / X) (w694113 : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← w694113, w042980, hc]
  field_simp

theorem w275963 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)}
    {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    w553964 (w (some none) (X / Y)) = 0 ∧ w875373 (w (some none) (X / Y)) = -1 := by
  have hG := h.w422136.1
  have hsum := h.w772907.sum
  have w728137 := h.w772907.prod
  have hX : X ≠ 0 := by rintro rfl; simp at w728137
  have hY : Y ≠ 0 := by rintro rfl; simp at w728137
  have w512847 : Z ≠ 0 := by rintro rfl; simp at w728137
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.w641148
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have w042980 : zp ≠ 0 := by rw [h.w733527]; exact div_ne_zero w512847 hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨w147078, w884877⟩ := w925746 w285021 (w (some none)) hG w042980
  obtain ⟨w005232, w734129⟩ := w739595 w285021 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with w573381
  set A := algebraMap (PadicAlgCl p) F α with w948971
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) w042980
  have hvu : w553964 (v u) = 0 ∧ w875373 (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ w042980
    have m := w558577 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr w042980)
    rw [← map_mul, e, w005232, w734129, w147078, w884877] at m
    constructor <;> linarith [m.1, m.2]
  have w563252 : v zp < 1 := by
    rw [w754105 _ ((Valuation.ne_zero_iff v).mpr w042980), w147078]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) w285021.thin
  have w200873 : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact w563252
  have w075269 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at w200873
    exact zero_ne_one w200873
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.w733527]
    field_simp
  have w694113 : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination w728137
  have w759487 : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact w050396 A X Y Z zp _ hA hX w512847 h.w733527 w694113 (by rw [map_pow, map_inv₀, w948971])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have w458178 : η ≠ 0 := div_ne_zero hY hA
  have w087017 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← w759487, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact w075269 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have w987726 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr w458178
  have w382659 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr w087017
  have w107972 : w553964 (v η) + (w553964 (v (1 - η)) + w553964 (v (1 - η))) = 0 ∧
      w875373 (v η) + (w875373 (v (1 - η)) + w875373 (v (1 - η))) = 1 := by
    have hl := congrArg v w759487
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, w200873, one_mul, mul_one] at hl
    have m1 := w558577 (v (1 - η)) (v (1 - η)) w382659 w382659
    have w066881 := w558577 (v η) (v (1 - η) * v (1 - η)) w987726 (mul_ne_zero w382659 w382659)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at w066881
    exact ⟨w066881.1.symm, w066881.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, w080336.2] at w107972
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at w107972
      rcases (w120233 _ w987726).mp hgt with h' | ⟨h', _⟩
      · linarith [w107972.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, w080336.1, w080336.2] at w107972
  have w721173 := congrArg v hs
  rw [map_mul, map_mul, w200873, one_mul, hb] at w721173
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := w558577 _ _ hs0 w987726
  rw [w721173, w080336.1, w080336.2] at m
  constructor <;> linarith [m.1, m.2, w107972.1, w107972.2]

theorem w880263 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)}
    {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w)
    (r : PadicAlgCl p) (d : Option (Option (w626337 p))) :
    w875373 (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = w447534 r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.w881442.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact w171342 w156639 (w none) h.w165781.1 r hz
  · obtain ⟨hl, ho⟩ := w275963 h
    simp only [w447534]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.w881442.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (w120233 _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases w575353 : r = 0
        · rw [w575353, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := w739595 w285021 false _ h.w422136.1 r w575353
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using w575353)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (w120233 _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have w575353 : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := w739595 w285021 false _ h.w422136.1 r w575353
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using w575353)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [w900493 _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact w171342 (w776185 q) _ (h.w497789 q).1 (r - rep q) (e ▸ hz)

theorem w875405 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)}
    {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, w875373 (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => w447534 r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact w080336.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.w881442.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (w558577 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, w880263 h a d, ih.2 d]

theorem w040164 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)}
    {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, w875373 (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => w447534 r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := w875405 h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (w558577 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (w006923 h).2.2.2.2 d _, hd d, zero_add]

theorem w854823 {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => w447534 r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => w447534 r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := w618686 a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem w365531 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)}
    {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, w513159⟩ := w040164 h P hP
  obtain ⟨w307765, w308868⟩ := w040164 h Q hQ
  have key : ∀ d, w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => w447534 r d).sum -
        (Q.roots.map fun r => w447534 r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ w307765
    have m := w558577 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 w307765))
      ((Valuation.ne_zero_iff (w d)).mpr w307765)
    rw [← map_mul, e, w513159 d, w308868 d] at m
    omega
  obtain ⟨f1, s1⟩ := w854823 (p := p) P.roots
  obtain ⟨f2, s2⟩ := w854823 (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem w482714 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, w875373 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, w579066 w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := w365531 h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have w307765 := (w040164 h Q hQ).1
  obtain ⟨t, ht⟩ := h.w422136.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases w462405 : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp w462405, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ w307765, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ w307765]
  obtain ⟨w539228, hsum'⟩ := w365531 h _ Q w462405 hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (w040164 h _ w462405).1 w307765
  rw [← e] at w539228 hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := w811590 h
  have hD := w006923 h
  by_contra hcon
  have hw0 : w579066 w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ w553964 (w579066 w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((w754105 _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have w239942 : w553964 (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((w120233 _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (w120233 _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, w553964 (w d g) = 0 ∧ 0 ≤ w875373 (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [w120233 _ hn] at h1
    have hl : w553964 (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < w875373 (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (w754105 _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have w596599 : (Function.support fun d => w875373 (w d g)).Finite := w539228
  rw [finsum_eq_sum _ w596599] at hsum'
  have hmem : some none ∈ w596599.toFinset := w596599.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => w875373 (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem w725418 {γ : Γ} (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) (h1 : γ < 1) : w553964 γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have w278936 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [w875373] using w088828
    simp only [w553964, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem w858565 {γ : Γ} (h0 : γ ≠ 0) (hlg : w553964 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [w553964, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem w513207 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      w579066 w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := w599929 h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with w125413
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [w125413, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := w725418 ((Valuation.ne_zero_iff _).2 hu)
      ((w006923 h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      w858565 ((Valuation.ne_zero_iff _).2 hu) (by rw [w811590 h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem w003800 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {w156639 : w289150 l D (X / Y) (α⁻¹ ^ 3)} {w285021 : w289150 l D zp (α⁻¹ ^ 3)}
    {w776185 : ∀ q : w626337 p, w289150 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (w626337 p)) → Valuation F Γ} (h : w199544 α X Y Z zp w156639 w285021 w776185 w) :
    (∀ g, {d | w875373 (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, w875373 (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, w579066 w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [w875373]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := w513207 h g hg
      simp_rw [hw]
      exact (w482714 h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [w875373]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := w513207 h g hg
      simp_rw [hw]
      exact (w482714 h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := w513207 h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with w125413
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (w482714 h P Q hP hQ).2.2 hr1
    have w408943 : w579066 w r ≤ 1 := by
      show proj (w (some (some (v122109 p))) r) ≤ 1
      calc proj (w (some (some (v122109 p))) r) ≤ proj 1 := w093218 (hr1 _)
        _ = 1 := map_one proj
    have hgr : w579066 w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' w408943) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem w785728 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [w553964, w875373]

theorem w933263 : w875373 (0 : Γ) = 0 := by simp [w875373]

theorem w763922 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (w785728 1).2]
  simp

theorem w022867 {γ : Γ} (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [w933263] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(w785728 x).1] at hl
  rw [(w785728 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem w048770 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have w713276 : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp w713276
  rw [← hx] at hl ho ⊢
  rw [(w785728 x).1] at hl
  rw [(w785728 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem w198615 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [w048770 hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem w112073 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, w048770 hu hP]
  rw [w048770 hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (w198615 hu hs Q)) hs

theorem w729886 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht w098450 using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, w098450 k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem w676640 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (w088828 : w875373 (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => w088828 (by rw [h]; exact w763922)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have w573381 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        w112073 hu hs _ hr.1]
      rw [w112073 hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w198615 hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at w573381
    exact zero_ne_one w573381
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have w573381 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        w112073 hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, w112073 hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w198615 hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at w573381
    exact pow_ne_zero _ hg0 w573381.symm

theorem w634667 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {w776185 : ∀ (j : Fin 3) (q : w626337 p), w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : w889322 α v w156639 w776185) :
    ∀ g : F, {i | ∃ a, w231743 (w352117 α i) a ∧ w875373 ((w887793 w156639 w776185 i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h w933263
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => w729886 (h.w881442 j).deg hg
  choose n A w671926 hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → w626337 p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (w836739 p) ⟨x, hx⟩ else v122109 p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (w626337 p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, w088828⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change w231743 0 a at ha
    change w875373 ((w776185 j q).u a g) ≠ 0 at w088828
    obtain ⟨w618899, w472461⟩ := (w776185 j q).place a ha
    have hs : (w776185 j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact w022867 (w618899.1 _) (by rw [w472461]; norm_num)
    have w432456 := w676640 w618899 hs (hsum j) w088828
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (w671926 j) (hAn j))).mpr w432456)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have w350689 : ‖a‖ < 1 := ha.1
    have hq := w537716 q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl w350689.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h w350689) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (w836739 p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := w836739 p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact w350689
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem w704968 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem w152421 : w875373 (1 : Γ) = 0 := by
  simp [w875373]
  rfl

theorem w806408 : w875373 (0 : Γ) = 0 := by
  simp [w875373]

theorem w948497 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  w704968 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem w620161 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w948497 hu hc).le

theorem w384027 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [w948497 hu hc] at h
  exact lt_irrefl _ h

theorem w884517 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [w948497 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (w620161 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have w307765 : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ w307765 ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem w871648 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w620161 hu _) (pow_le_one' hg _)

theorem w431779 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem w387080 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : w875373 (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, w806408] at hg
    exact hg rfl
  · intro h
    rw [h, w152421] at hg
    exact hg rfl

theorem w430932 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {w586492 : F} (w878120 : w586492 ≠ 0) (hg0 : u w586492 ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (w871648 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := w884517 hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, w098450⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have w681963 : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at w098450; exact he w098450
    have ht : t ≠ 0 := by rintro rfl; simp at w098450; exact he w098450
    rw [w098450, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := w431779 u _ hE w586492
  have h2 := w431779 u _ hE w586492⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr w878120))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem w286326 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (w420040 : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg w420040
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (w620161 hu c)

theorem w825928 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have w767044 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, w948497 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, w948497 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (w620161 hu c)

theorem w751675 {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have w055743 := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have w619423 : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have w869464 : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases w869464 with hb1 | hc1
    · left
      have w005232 : ‖c‖ < ‖α‖ := not_le.mp fun h => w619423 ⟨hb1, h⟩
      refine ⟨hb1, w005232, ?_⟩
      by_contra w713276
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm w713276)
      have h2 := heq _ hbc (max_lt hlt' (w005232.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => w619423 ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra w713276
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc w713276
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem w559959 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {w776185 : ∀ (j : Fin 3) (q : w626337 p),
      w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : w889322 α v w156639 w776185) {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, w231743 (w352117 α i) a ∧ ∀ g, u g ≤ 1 ↔ (w887793 w156639 w776185 i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (w836739 p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := w836739 p) ⟨b, hb⟩
  have hIn : w231743 (0 : PadicAlgCl p) (b - rep (Quotient.mk (w836739 p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (w836739 p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.w878824 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem w126565 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {w776185 : ∀ (j : Fin 3) (q : w626337 p),
      w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : w889322 α v w156639 w776185) {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, w231743 (w352117 α i) a ∧ ∀ g, u g ≤ 1 ↔ (w887793 w156639 w776185 i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.w140267 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem w044006 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {w156639 : ∀ j : Fin 3, w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {w776185 : ∀ (j : Fin 3) (q : w626337 p), w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : w889322 α v w156639 w776185) :
    ∀ u, w877358 (PadicAlgCl p) u → (∃ g, w875373 (u g) ≠ 0) →
      ∃ i a, w231743 (w352117 α i) a ∧ ∀ g, u g ≤ 1 ↔ (w887793 w156639 w776185 i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨w586492, hg0⟩ := hnt
  obtain ⟨w878120, w732843⟩ := w387080 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.w641148
    rw [norm_zero] at this
    linarith
  have w914526 : u (algebraMap (PadicAlgCl p) F α) = 1 := w948497 hu hα0
  by_cases w264725 : ∀ i, u (v i) ≤ 1
  · have w313712 : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (w264725 i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.w881442 i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (w264725 _)) (w264725 _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have w021574 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.w881442 j).deg]; norm_num)
      exact w430932 hu w878120 w732843 hfin (by rw [map_div₀, w313712, w313712, div_one])
    choose bs hbs using w021574
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have w573381 : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.w881442 i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have w570746 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [w573381]
        refine w825928 hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, w313712, w313712, div_one]
      refine w884517 hu (w313712 i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using w570746
    choose r hr using hres
    have w328216 : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.w881442 j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (w384027 hu hlt)
    have w612984 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := w286326 hu
        (w286326 hu (hr j) (hr (j + 1)) (w264725 _)) (hr (j + 2)) (w264725 _)
      rw [(h.w881442 j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (w384027 hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := w612984 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => w825928 hu (hr j) (hr (j + 1)) (w313712 _)
    have w139120 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => w825928 hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) w914526
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.w641148
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, w612984 m, norm_one]
    rcases w751675 h.w641148 (w328216 m) (w612984 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine w126565 h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (w139120 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine w559959 h hu m _ _ ?_ ?_ (hsj _) (w139120 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine w559959 h hu (m + 2) _ _ ?_ ?_ (hsj _) (w139120 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at w264725
    obtain ⟨m, hm⟩ := w264725
    rw [not_le] at hm
    have w619423 : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have w387345 := (h.w881442 m).sum
      have w527694 := congrArg u (h.w881442 m).prod
      rw [map_mul, map_mul, map_one] at w527694
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [w527694] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [w527694] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← w387345]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le w914526.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, w300777⟩ := w619423
    refine w559959 h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.w881442 j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le w914526.le w300777.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, w914526, div_one]
      exact w300777

end w958865

theorem w120138 : w721060 := by
  intro hC hG hU w948087 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := w958865.w634286 x y with w573381
  have hT := w958865.w009878 hd hα
  have hE := fun j => w958865.w889146 (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have w353514 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have w988771 : v078632 D := w948087 p F D α x y hd w353514
  have w306050 : ∀ j : Fin 3, ∃ H : w289150 l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.tov930451.w077896 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      w440473 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose w156639 hAF w261986 using w306050
  have w840653 : ∀ (j : Fin 3) (q : w958865.w626337 p),
      ∃ H : w289150 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (w958865.rep (p := p) q)) 0,
      H.tov930451.w077896 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      w440473 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (w958865.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (w958865.w537716 q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose w776185 hDF w758293 using w840653
  have hW : ∀ (i : Fin 3 × Option (w958865.w626337 p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → w958865.w352117 α i ≠ 0) → w958865.w448813 (w958865.w887793 w156639 w776185 i) b w := by
    intro i b
    by_cases hb : b = false → w958865.w352117 α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (w958865.w887793 w156639 w776185 i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (w958865.w887793 w156639 w776185 i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let w685206 : Fin 3 → Option (Option (w958865.w626337 p)) → Valuation F Γ :=
    fun j d => W (w958865.w533252 j d).1 (w958865.w533252 j d).2
  have w447083 : ∀ j : Fin 3, w958865.w199544 α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (w156639 j) (w156639 (j + 2)) (w776185 j) (w685206 j) := by
    intro j
    have w337249 : w958865.w279396 D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { w282760 := hl, flow := w988771, w641148 := hα, w881442 := hT j, w772907 := w337249
        w733527 := by rw [h3]
        w140267 := hAF j, w174450 := w261986 j
        w515522 := by have := hAF (j + 2); rwa [h4] at this
        w042073 := by have := w261986 (j + 2); rwa [h4] at this
        w878824 := hDF j, w842797 := w758293 j
        w165781 := hW (j, none) true (by simp)
        w422136 := hW (j + 2, none) false (fun _ => hc0)
        w497789 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → v895175 p (PadicAlgCl p) F D := fun j =>
    { w579066 := w958865.w579066 (w685206 j)
      δ0 := (w776185 j (w958865.v122109 p)).δ 0
      Dir := Option (Option (w958865.w626337 p))
      w := w685206 j
      δ := w958865.w098721 (w156639 j) (w156639 (j + 2)) (w776185 j)
      small := (w958865.w006923 (w447083 j)).1
      w342915 := (w958865.w006923 (w447083 j)).2.1
      size := w958865.w811590 (w447083 j)
      const := (w958865.w006923 (w447083 j)).2.2.2.2
      scale := (w958865.w006923 (w447083 j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (w447083 j).w165781.2.2.2
        · exact (w447083 j).w422136.2.2.2
        · exact ((w447083 j).w497789 q).2.2.2
      fin := (w958865.w003800 (w447083 j)).1
      sum := (w958865.w003800 (w447083 j)).2.1
      regular := (w958865.w003800 (w447083 j)).2.2
      w121116 := (w958865.w006923 (w447083 j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (w447083 j).w165781.2.1
        · exact (w447083 j).w422136.2.1
        · exact ((w447083 j).w497789 q).2.1
      compat := w958865.w291372 (w447083 j) hU }
  have w977455 : w958865.w889322 α v w156639 w776185 :=
    { w282760 := hl, flow := w988771, w641148 := hα, w881442 := hT, w140267 := hAF, w174450 := w261986, w878824 := hDF, w842797 := w758293 }
  let A : v420879 l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (w958865.w626337 p)
      z := w958865.w391663 v
      c := w958865.w352117 α
      H := w958865.w887793 w156639 w776185
      w156992 := fun e => w958865.w533252 e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [w958865.w533252, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      w069986 := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [w958865.w533252, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(w447083 j).w165781.1, rfl⟩
        · exact ⟨(w447083 j).w422136.1, rfl⟩
        · exact ⟨((w447083 j).w497789 q).1, rfl⟩
      w748480 := by
        rintro ⟨j, _ | q⟩
        · exact (w958865.w547131 (l := l) (hT j) hα).1 _ (hAF j)
        · exact (w958865.w547131 (l := l) (hT j) hα).2 _ (w958865.w537716 q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (w958865.w533252 (p := p) j d).1 = (w958865.w533252 (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [w958865.w533252, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      w312980 := w958865.w634667 w977455
      all := w958865.w044006 w977455 }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, w261986 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (w958865.w537716 q), hDF j q, w758293 j q⟩

end w439130.w057554
