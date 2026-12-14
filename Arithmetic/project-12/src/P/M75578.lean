import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w818691

def v115716 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (w553964 γ)

def w392675 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / v407895 D U

def w755224 {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (v115716 (w (b 0)) * v115716 (w (b 1))) ^ (1 / 4 : ℝ) / v115716 (n746359 w b) ^ (1 / 2 : ℝ)

def w927159 (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def w372297 {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def w737117 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (w281531 D δ b (w372297 N b))) (ω' * N (w281531 D δ (w023256 b) (w372297 N (w023256 b)))))

def w991617 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (w563421 D b) ≤ κ * θ ∧
  ω * N (v930430 D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (w563421 D b) < 1 ∧ N (2 * w721339 D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (w563421 D b) ≤ κ * ω')

theorem w059259 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem w269270 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [w553964]

theorem w631425 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [w875373]

theorem w535358 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem w787825 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : w553964 (γ * η) = w553964 γ + w553964 η := by
  obtain ⟨r, n, rfl⟩ := w059259 hγ
  obtain ⟨r', n', rfl⟩ := w059259 hη
  rw [w535358, w269270, w269270, w269270]

theorem w868172 (a b : Γ) : v115716 (a * b) = v115716 a * v115716 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [v115716]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [v115716]
  rw [v115716, v115716, v115716, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, w787825 ha hb,
    Real.exp_add]

theorem w012925 : v115716 (1 : Γ) = 1 := by
  have h := w868172 1 1
  rw [one_mul] at h
  have hp : v115716 (1 : Γ) ≠ 0 := by
    rw [v115716, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem w750608 (a b : Γ) : v115716 (a / b) = v115716 a / v115716 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [v115716]
  have hi : v115716 b⁻¹ * v115716 b = 1 := by
    rw [← w868172, inv_mul_cancel₀ hb, w012925]
  rw [div_eq_mul_inv, w868172, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem w666158 (a : Γ) (n : ℕ) : v115716 (a ^ n) = v115716 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w012925]
  | succ n ih => rw [pow_succ, pow_succ, w868172, ih]

theorem w688421 (a : Γ) : 0 ≤ v115716 a := by
  unfold v115716
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem w775428 (a : Γ) : v115716 a = 0 ↔ a = 0 := by
  unfold v115716
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem w082499 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : w553964 γ ≤ w553964 η := by
  obtain ⟨r, n, rfl⟩ := w059259 hγ
  obtain ⟨r', n', rfl⟩ := w059259 hη
  rw [w269270, w269270]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w522399 {a b : Γ} (h : a ≤ b) : v115716 a ≤ v115716 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(w775428 0).2 rfl]
    exact w688421 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [v115716, v115716, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (w082499 ha hb h)

theorem w590286 {a b : Γ} (h : v115716 a < v115716 b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (w522399 h'))

theorem w058730 (a b : Γ) : v115716 (max a b) = max (v115716 a) (v115716 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w522399 h)]
  · rw [max_eq_left h, max_eq_left (w522399 h)]

theorem w925986 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 a = w553964 b ↔ v115716 a = v115716 b := by
  rw [v115716, v115716, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem w735151 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : w875373 a = w875373 b)
    (hs : v115716 a ≤ v115716 b) : a ≤ b := by
  rw [v115716, v115716, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := w059259 ha
  obtain ⟨r', n', rfl⟩ := w059259 hb
  rw [w269270, w269270] at hs
  rw [w631425, w631425] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem w247844 (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ w875373 a = 0 ∧ v115716 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [w631425, neg_zero]
  · rw [v115716, if_neg WithZero.coe_ne_zero, w269270, Real.exp_log hr]

theorem w028079 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    v115716 (w (g + h)) ≤ max (v115716 (w g)) (v115716 (w h)) := by
  rw [← w058730]
  exact w522399 (w.map_add g h)

theorem w438196 (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = v115716 (w g) := by
  refine ⟨{ toFun := fun g => v115716 (w g)
            map_mul' := fun g h => by
              show v115716 (w (g * h)) = v115716 (w g) * v115716 (w h)
              rw [w.map_mul, w868172]
            nonneg' := fun g => w688421 _
            eq_zero' := fun g => by
              show v115716 (w g) = 0 ↔ g = 0
              rw [w775428, Valuation.zero_iff]
            add_le' := fun g h => by
              show v115716 (w (g + h)) ≤ v115716 (w g) + v115716 (w h)
              exact (w028079 w g h).trans
                (max_le_add_of_nonneg (w688421 _) (w688421 _)) },
    fun g h => w028079 w g h, fun g => rfl⟩

theorem w741066 (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) : w755224 (fun g => v115716 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := w522399 (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [w868172, w058730] at this
  · have := w522399 (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [w868172, w868172] at this
  · have := w522399 hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [w868172] at this

theorem w634197 (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, n746359 w b = w (b i)) ∧ ∀ j, w (b j) ≤ n746359 w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem w022986 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : v115716 (S.w d g) = v115716 (S.w579066 g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [v115716, v115716, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem w921634 :
    (∀ a b : Γ, v115716 (a * b) = v115716 a * v115716 b) ∧ (∀ a b : Γ, v115716 (a / b) = v115716 a / v115716 b) ∧
    (∀ (a : Γ) (n : ℕ), v115716 (a ^ n) = v115716 a ^ n) ∧ (∀ a : Γ, 0 ≤ v115716 a) ∧
    (∀ a : Γ, v115716 a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → v115716 a ≤ v115716 b) ∧
    (∀ a b : Γ, v115716 a < v115716 b → a < b) ∧ (∀ a b : Γ, v115716 (max a b) = max (v115716 a) (v115716 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (w553964 a = w553964 b ↔ v115716 a = v115716 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → w875373 a = w875373 b → v115716 a ≤ v115716 b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ w875373 a = 0 ∧ v115716 a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = v115716 (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      v090508 2 w δ → w755224 (fun g => v115716 (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, n746359 w b = w (b i)) ∧ ∀ j, w (b j) ≤ n746359 w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : v895175 2 K F D) d g, v115716 (S.w d g) = v115716 (S.w579066 g)) := by
  exact ⟨w868172, w750608, w666158, w688421,
    w775428, fun _ _ h => w522399 h, fun _ _ h => w590286 h,
    w058730, fun _ _ ha hb => w925986 ha hb,
    fun _ _ ha hb ho hs => w735151 ha hb ho hs, w247844,
    fun F _ w => w438196 F w, fun F _ w δ hA => w741066 F w δ hA,
    fun F _ w b => w634197 F w b, fun K F _ _ _ D S d g => w022986 K F D S d g⟩

theorem w239565 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem w053398 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : w755224 N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem w552666 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : w755224 N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (w239565 N hN _ _).trans (max_le (w053398 N δ hδ).2.1 h)

theorem w090861 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : v407895 D U⁻¹ = -v407895 D U := by
  unfold v407895
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem w968394 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (w563421 D b) / lam D b +
      c * w563421 D b * (δ (b 0 / b 1) / (b 0 / b 1) - w563421 D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have w252782 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam v407895; field_simp
  have w838079 : D (b 0 / b 1) = w563421 D b * lam D b * (b 0 / b 1) := by
    unfold w563421 v407895; field_simp
  unfold w281531 w721339 w403562 symbol
  rw [w252782, w838079]
  field_simp

theorem w398865 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    w281531 D δ' b c - w281531 D δ b c =
      (δ' (w563421 D b) - δ (w563421 D b) - φ * D (w563421 D b)) +
      c * w563421 D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (v930430 D b c - w563421 D b) := by
  rw [w968394 D δ' b c h2 hb hl, w968394 D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have w252782 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam v407895; field_simp
  have w838079 : D (b 0 / b 1) = w563421 D b * lam D b * (b 0 / b 1) := by
    unfold w563421 v407895; field_simp
  unfold v930430
  rw [w252782, w838079]
  field_simp
  ring

theorem w641377 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (w392675 D δ U (g * h) - g * w392675 D δ U h - h * w392675 D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (w392675 D δ U (g + h) - w392675 D δ U g - w392675 D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → v407895 D U ≠ 0 → w392675 D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → v407895 D U ≠ 0 → N (w392675 D δ U⁻¹ g - w392675 D δ U g) ≤ N 2 * N (D g / v407895 D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (w281531 D δ' b c - w281531 D δ b c) ≤ N 2 * max (N (w563421 D b)) (N (v930430 D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (w392675 D δ (b 1 / b 3) (v407895 D (b 2 / b 3) / lam D b) + w281531 D δ (w023256 b) 0) ≤
        N 2 * max (N (v407895 D (b 2 / b 3) / lam D b))
          (N (D (v407895 D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := w053398 N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : w392675 D δ U (g * h) - g * w392675 D δ U h - h * w392675 D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold w392675; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : w392675 D δ U (g + h) - w392675 D δ U g - w392675 D δ U h = δ (g + h) - δ g - δ h := by
      unfold w392675; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold v407895; rw [h, zero_div]
    unfold w392675 v407895
    field_simp
    ring
  · intro U g hU hom
    have e : w392675 D δ U⁻¹ g - w392675 D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / v407895 D U) := by
      unfold w392675; rw [w090861 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (w552666 N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have w287166 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have w472162 : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have w924906 := hb 3
      have w252782 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam v407895; field_simp
      have e : w281531 D δ' b c - w281531 D δ b c = 0 := by
        unfold w281531
        simp only [w472162, h2, mul_zero, zero_mul, add_zero]
        rw [w252782]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [w398865 D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (w563421 D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have w512847 := w239565 N hN (v930430 D b c) (w563421 D b)
      refine (w239565 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) w287166)
      · rw [map_mul, map_mul]
        calc N c * N (w563421 D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (w563421 D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (w563421 D b) := by ring
          _ ≤ N 2 * max (N (w563421 D b)) (N (v930430 D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) w287166
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (v930430 D b c)) (N (w563421 D b)) := mul_le_mul hC w512847 (N.nonneg _) w287166
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : w023256 b 1 / w023256 b 3 = (b 1 / b 3)⁻¹ := by simp [w023256]
    have ha' : w023256 b 0 / w023256 b 1 = b 2 / b 3 := by simp [w023256]
    have w078144 : lam D (w023256 b) = -lam D b := by
      unfold lam; rw [hx', w090861 D _ hx]
    have w348573 : w563421 D (w023256 b) = -(v407895 D (b 2 / b 3) / lam D b) := by
      unfold w563421; rw [ha', w078144, div_neg]
    have e : w392675 D δ (b 1 / b 3) (v407895 D (b 2 / b 3) / lam D b) + w281531 D δ (w023256 b) 0 =
        (δ (-(v407895 D (b 2 / b 3) / lam D b)) + δ (v407895 D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (v407895 D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold w392675 w281531
      rw [w348573, hx', w078144, map_neg, div_inv_eq_mul, show v407895 D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (w239565 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (w552666 N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem w585055 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w198157 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    w563421 D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (w563421 D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam v407895
    rw [w585055 D _ _ h3]
    field_simp
  have ht : w563421 D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold w563421
    rw [hl]
    unfold v407895
    rw [w585055 D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [w585055 D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem w840019 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → w563421 D (w023256 b) = (b 0 * w563421 D b + (b 0 + b 1)) / b 2 ∧
      v930430 D (w023256 b) 1 = -(b 0 / b 2) * v930430 D b 1) ∧
    (1 + w563421 D b ≠ 0 → w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(w563421 D b / (1 + w563421 D b)) ∧
      v930430 D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(v930430 D b 1 / (1 + w563421 D b) ^ 3) + (c - 1) * (w563421 D b / (1 + w563421 D b)) ^ 2) ∧
    (1 - v407895 D (b 2 / b 3) / lam D b ≠ 0 →
      w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) = w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b) ∧
      v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (v930430 D b c - w563421 D b * (v407895 D (b 2 / b 3) / lam D b) +
          w563421 D b * (D (v407895 D (b 2 / b 3) / lam D b) / lam D b) / (1 - v407895 D (b 2 / b 3) / lam D b)) /
          (1 - v407895 D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * w793085 D δ b / lam D b = -(w392675 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨w702372, t0, d0⟩ := w198157 D b hb
  have ha : ∀ i, w023256 b i ≠ 0 := by
    intro i; fin_cases i <;> simp [w023256, hb]
  obtain ⟨l1, t1, d1⟩ := w198157 D (w023256 b) ha
  have w394836 : w023256 b 0 = b 2 := rfl
  have w698807 : w023256 b 1 = b 3 := rfl
  have w888129 : w023256 b 3 = b 1 := rfl
  rw [w394836, w698807, w888129] at t1 d1
  rw [w698807, w888129] at l1
  obtain ⟨q, w146431⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [w146431]; ring
  rw [← w146431] at w702372 t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [w702372, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have w469865 : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have w441559 : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold v930430
    rw [d1, d0, t1, t0, l1, w702372]
    constructor
    · field_simp
      rw [w146431, w469865, hx2]
      ring
    · field_simp
      rw [w146431, w441559, w469865, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨w079641, t2, d2⟩ := w198157 D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have w368467 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have w745275 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have w857468 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [w368467, w745275, w857468] at t2 d2
    rw [w745275, w857468] at w079641
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 w079641
    have w310858 : 1 + w563421 D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, w146431]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [w310858, h, mul_zero, zero_div]
    unfold v930430
    rw [w310858, d2, d0, t2, t0, w079641, w702372]
    constructor
    · field_simp
      subst w146431 hrd
      ring
    · field_simp
      subst w146431 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨w166225, w823203, d3⟩ := w198157 D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have w368467 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have w745275 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have w857468 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [w368467, w745275, w857468] at w823203 d3
    rw [w745275, w857468] at w166225
    obtain ⟨s, w361782⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← w361782] at w823203 d3 w166225
    have w371273 : v407895 D (b 2 / b 3) / lam D b = -w563421 D (w023256 b) := by
      rw [t1, w702372]
      unfold v407895
      rw [w585055 D _ _ h3]
      field_simp
    have h1B : 1 - v407895 D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [w371273, t1]
      field_simp
      rw [w361782, w146431]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold v930430
    rw [h1B, w371273, map_neg, d3, d1, d0, w823203, t1, t0, w166225, w702372]
    constructor
    · field_simp
    · field_simp
      subst w146431 w361782
      ring
  · intro w254759
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam v407895; rw [h, zero_div]
    unfold w793085 w403562 symbol w392675 lam v407895
    field_simp
    ring

theorem w189908 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem w841432 {F : Type} [Field F] (m : F → F) (U s v0 v2 w563421 w420775 Y Y' : F)
    (w961853 : v0 = s - U) (w291978 : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m w563421) (h0 : m 0 = 0)
    (hG : v2 * w420775 = v0 * w563421 + s) :
    U * Y - Y' - (1 + w563421 + w420775) * m s - s * (Y + Y') =
      (1 + s) * (m w420775 - Y') +
        w420775 * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * w420775) - v2 * m w420775 - w420775 * m v2) - w563421 * (m (v0 + U) - m v0 - m U) +
        (m (v0 * w563421) - v0 * m w563421 - w563421 * m v0) + (m (v0 * w563421 + s) - m (v0 * w563421) - m s) := by
  have e1 : m (v2 * w420775) = m (v0 * w563421 + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [w961853, sub_add_cancel]
  have w694113 : m (v2 + (1 + s)) = 0 := by rw [w291978, neg_add_cancel, h0]
  rw [e1, e2, w694113, hU, hY]
  subst w961853 w291978
  ring

theorem w936757 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * w281531 D δ u 0 - w281531 D δ (w023256 u) 0 -
        (1 + w563421 D u + w563421 D (w023256 u)) * w392675 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (w281531 D δ u 0 + w281531 D δ (w023256 u) 0)) ≤
      N 2 * max (max (N (w563421 D u)) (N (w563421 D (w023256 u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (w563421 D (w023256 u)) / lam D u))) := by
  obtain ⟨⟨w522544, hδ1, -⟩, hmul, w081924, w492985, hinv, -, -⟩ := w641377 D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := w840019 D δ u 0 hu hl
  have w360284 : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self w360284.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one w360284]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have w416294 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : w281531 D δ (w023256 u) 0 = w392675 D δ (u 1 / u 3)⁻¹ (w563421 D (w023256 u)) := by
    have a1 : w023256 u 1 = u 3 := rfl
    have a3 : w023256 u 3 = u 1 := rfl
    simp only [w281531, w392675, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := w841432 (w392675 D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (w563421 D u) (w563421 D (w023256 u)) (w281531 D δ u 0) (w281531 D δ (w023256 u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (w492985 _ w416294 hl)
    (by simp only [w281531, w392675, lam, zero_mul, add_zero])
    (by simp only [w392675, w522544, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (w563421 D u)) (N (w563421 D (w023256 u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (w563421 D (w023256 u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (w563421 D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (w563421 D (w023256 u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have w065424 : N (D (w563421 D (w023256 u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have w646646 : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (w392675 D δ (u 1 / u 3) (w563421 D (w023256 u)) - w281531 D δ (w023256 u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (w563421 D (w023256 u)) w416294 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left w065424 t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (w392675 D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [w392675, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have w074002 : N (w563421 D (w023256 u) * (w392675 D δ (u 1 / u 3) 1 +
      (w392675 D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        w392675 D δ (u 1 / u 3) (u 2 / u 3) -
        w392675 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (w392675 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - w392675 D δ (u 1 / u 3) 1 -
        w392675 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) w646646
    have w574061 := (w081924 (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have w727708 := (w081924 (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (w189908 N hN (w189908 N hN hm1 w574061).1 w727708).1
  have w561525 : N (w392675 D δ (u 1 / u 3) (u 2 / u 3 * w563421 D (w023256 u)) -
      u 2 / u 3 * w392675 D δ (u 1 / u 3) (w563421 D (w023256 u)) -
      w563421 D (w023256 u) * w392675 D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have w276988 : N (w563421 D u * (w392675 D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      w392675 D δ (u 1 / u 3) (u 0 / u 3) - w392675 D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) w646646
    exact (w081924 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (w392675 D δ (u 1 / u 3) (u 0 / u 3 * w563421 D u) -
      u 0 / u 3 * w392675 D δ (u 1 / u 3) (w563421 D u) - w563421 D u * w392675 D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have w811975 : N (w392675 D δ (u 1 / u 3) (u 0 / u 3 * w563421 D u + (u 0 + u 1) / u 3) -
      w392675 D δ (u 1 / u 3) (u 0 / u 3 * w563421 D u) - w392675 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (w081924 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (w189908 N hN (w189908 N hN (w189908 N hN (w189908 N hN
    (w189908 N hN T1 w074002).1 w561525).2 w276988).2 T5).1 w811975).1

theorem w711849 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem w892251 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact w711849 hN hx (by rwa [AbsoluteValue.map_neg])

theorem w486951 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem w153034 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (w706330 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (w403562 D δ g h / v407895 D h) = δ g / g - δ h / h * (v407895 D g / v407895 D h) := by
  unfold w403562 symbol v407895
  field_simp

theorem w599290 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : w755224 N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem w611374 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : w755224 N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem w931306 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : w755224 N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem w646962 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : w755224 N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact w892251 hN (w599290 hδ) h

theorem w871178 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : w755224 N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := w486951 hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have w846707 : 0 ≤ N t := N.nonneg t
  have w038255 : N t ≤ 1 := ht.le
  have w926895 := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at w926895
  have E2 := w611374 hδ t
  have w209888 := w646962 hN hδ hs0
  have w608183 := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left w038255, mul_one] at w608183
  have w248003 := w599290 hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine w711849 hN (w892251 hN (w711849 hN w926895 ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left w209888 w846707
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (w711849 hN w608183 w248003) w846707

theorem w744399 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (w563421 D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (w281531 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (w281531 D δ b c - 2 * w721339 D δ b * (D (w563421 D b) / (lam D b * (1 + w563421 D b)) + (c + c') * w563421 D b)) /
          (1 + w563421 D b) ^ 2) ≤
      N 2 * max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have w055743 := hb 0
  have hb1 := hb 1
  have w924906 := hb 3
  have hs := w486951 hN ht
  have hs0 : 1 + w563421 D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have w732630 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have w643469 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero w055743 hb1
  have w416294 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 w924906
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [w732630, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, w643469]
    field_simp
  have w641463 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have w605702 : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + w563421 D b) := by
    show v407895 D (_ / _) = v407895 D (b 1 / b 3) * (1 + v407895 D (b 0 / b 1) / v407895 D (b 1 / b 3))
    rw [hU]
    unfold v407895
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [w605702]
    exact mul_ne_zero hl hs0
  have w635897 : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have w020332 : v407895 D (b 0 / b 1)⁻¹ = -v407895 D (b 0 / b 1) := by
    unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -w563421 D b / (1 + w563421 D b) := by
    show v407895 D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, w020332, w605702]
    show -v407895 D (b 0 / b 1) / (lam D b * (1 + w563421 D b)) =
      -(v407895 D (b 0 / b 1) / lam D b) / (1 + w563421 D b)
    rw [neg_div, neg_div, div_div]
  have w534124 : D (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (w563421 D b) / (1 + w563421 D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have w291801 : 2 * w721339 D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * w563421 D b :=
    w153034 D δ _ _ ha0 w416294 w641463 h2'
  have w783333 : 2 * w721339 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (w403562 D δ (_ / _) (_ / _) / v407895 D (_ / _)) = _ - _ * (v407895 D (_ / _) / v407895 D (_ / _))
    rw [hA, hU]
    exact w153034 D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 w416294) w635897 h2'
  have hyc : w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (w563421 D b) / lam D b +
      c * w563421 D b * (2 * w721339 D δ b) := by
    unfold w281531
    ring
  have w742176 : w281531 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * w721339 D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold w281531
    rw [hU]
    ring
  have w100591 : v930430 D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (w563421 D b) / (1 + w563421 D b) ^ 2 / (lam D b * (1 + w563421 D b)) := by rw [w534124, w605702]
  have e1 := w871178 hN hδ ht
  have e2 := w931306 hδ ha0 w416294
  have w694113 := w646962 hN hδ ha0
  rw [w742176, hyc, w783333, w291801, w100591]
  generalize D (w563421 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-w563421 D b / (1 + w563421 D b)) = w092209 at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at w694113 ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 w694113 ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (w563421 D b) = dt at e1 ⊢
  generalize D (w563421 D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize w563421 D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have w846707 : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have w755456 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine w892251 hN (w892251 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ w846707 ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) w846707]
  calc _ = N ((w092209 + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine w711849 hN (w892251 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 w755456 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine w892251 hN w694113 ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc w846707) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem w956032 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem w752687 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : w755224 N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨w081924, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have w579870 : δ 0 = 0 := by
    have := w081924 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have w110546 : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := w081924 s (-s)
    rw [add_neg_cancel, w579870, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := w081924 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this w110546)) hneg)
  have w653026 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have w166399 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, w653026, hr, mul_one, mul_one] at w166399
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, w653026, one_mul]
  refine (w956032 N hN _ _).trans (max_le ((w956032 N hN _ _).trans
    (max_le w110546 w166399)) ?_)
  rw [N.map_mul, w653026, one_mul]; exact hsub

theorem w466543 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : w755224 N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := w752687 N hN δ hδ s hs
  have w653026 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [w653026, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem w105297 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w281531 D δ u c = δ (w563421 D u) - δ (u 1 / u 3) / (u 1 / u 3) * (v930430 D u c - w563421 D u) +
      c * w563421 D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have w641463 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * w563421 D u * 2 * w721339 D δ u = c * w563421 D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * w563421 D u ^ 2) := by
    simp only [w721339, w403562, symbol, w563421, lam, v407895]
    field_simp
  simp only [w281531, v930430]
  rw [hj]
  ring

theorem w602501 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (v407895 D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - w281531 D δ b c' / (1 - v407895 D (b 2 / b 3) / lam D b) -
        w563421 D b * w392675 D δ (b 1 / b 3) (v407895 D (b 2 / b 3) / lam D b) /
          (1 - v407895 D (b 2 / b 3) / lam D b) ^ 2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have w347809 := hb 2; have w789047 := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have w624511 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := w752687 N hN δ hδ _ ht
  have hr0 : (1 - v407895 D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨w944431, hZ2⟩ := (w840019 D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have w255646 : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have w459687 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - v407895 D (b 2 / b 3) / lam D b) := by
    have w641463 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [w255646, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - v407895 D (b 2 / b 3) / lam D b) = lam D b - v407895 D (b 2 / b 3) by
      field_simp]
    simp only [lam, v407895, s1, w624511]
    rw [w641463, w255646]
    field_simp
    ring
  have w604852 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [w459687]; exact mul_ne_zero hl hr0
  have w198855 := w105297 D δ _ c' hbs w604852 h2
  rw [s0, s1, w624511] at w198855
  have hyc := w105297 D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have w315701 : b 1 / b 2 ≠ 0 := div_ne_zero hB1 w347809
    have w573381 : b 2 / b 3 ≠ 0 := div_ne_zero w347809 w789047
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 w789047
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← w255646, ← N.map_mul, ← w255646] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [w255646]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := w466543 N hN δ hδ (w563421 D b) _ ht
  have hZT : N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b)) ≤
      max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (w956032 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have w675665 : D (b 2 / b 3) = v407895 D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [v407895]; field_simp
  have key : w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      w281531 D δ b c' / (1 - v407895 D (b 2 / b 3) / lam D b) -
      w563421 D b * w392675 D δ (b 1 / b 3) (v407895 D (b 2 / b 3) / lam D b) /
        (1 - v407895 D (b 2 / b 3) / lam D b) ^ 2 -
      w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b)) -
        δ (w563421 D b) / (1 - v407895 D (b 2 / b 3) / lam D b) -
        w563421 D b * δ (v407895 D (b 2 / b 3) / lam D b) / (1 - v407895 D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b)) := by
    rw [w198855, hyc, w944431, hZ2]
    simp only [w392675]
    rw [show v407895 D (b 1 / b 3) = lam D b from rfl, w675665]
    generalize δ (w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b)) = w402706
    generalize δ (v407895 D (b 2 / b 3) / lam D b) = w460061
    generalize D (v407895 D (b 2 / b 3) / lam D b) = w826686
    generalize δ (b 1 / b 2) = w714907
    generalize δ (b 1 / b 3) = w098115
    generalize δ (b 2 / b 3) = w431165
    generalize δ (b 0 / b 1) = w675595
    generalize δ (w563421 D b) = w277076
    generalize v930430 D b c' = w065886 at *
    generalize w563421 D b = T at *
    generalize v407895 D (b 2 / b 3) / lam D b = w144969 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := w956032 N hN _ _
    _ ≤ N 2 * max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem w851242 (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ w927159 t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have w578897 : t * θ ^ (1 / 7 : ℝ) ≤ w927159 t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have w053627 : θ ≤ w927159 t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have w532320 : 0 ≤ w927159 t θ := le_trans hθ w053627
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg w532320 hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (w927159 t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right w578897 hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (w927159 t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right w053627 hθ) 7

theorem w130806 (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have w960645 : 0 ≤ m := hm0.le
  have w404379 : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ w960645 hm) (pow_nonneg w960645 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ w404379 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg w960645 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem w970892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (w155282 : Θ < 1)
    (w739633 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = n746359 w b) (hH : w960669 D w δ b Θ)
    (w248932 : w875373 Θ = 0) :
    Real.sqrt (v115716 Θ) ^ 2 ≤ v115716 (w (b 1)) / v115716 (w (b 3)) ∧
    v115716 (w ((b 0 + b 1) / b 3)) ≤ w927159 (v115716 (w 2)) (Real.sqrt (v115716 Θ)) * Real.sqrt (v115716 Θ) ∧
    wt w b * v115716 (w (w563421 D b)) ≤ w927159 (v115716 (w 2)) (Real.sqrt (v115716 Θ)) * Real.sqrt (v115716 Θ) ∧
    v115716 (w (b 0 / b 1)) ^ 2 * v115716 (w (w721339 D δ b)) ^ 14 ≤ max (v115716 (w 2) ^ 7) (v115716 (w (b 0 / b 1)) ^ 2) ∧
    (v115716 (w (b 0)) = v115716 (w (b 1)) → v115716 (w (w563421 D b)) < 1) ∧
    (v115716 (w (b 0 + b 1)) < v115716 (w (b 1)) →
      v115716 (w (w392675 D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        v115716 (w 2) * Real.sqrt (v115716 Θ) * Real.sqrt (v115716 (w (b 1)) / v115716 (w (b 3)))) := by
  obtain ⟨hmul, w157548, w462571, hnn, hz, hmono, hlt, hmax, -, w088828, -, -, -, hnA, -⟩ := w921634
  obtain ⟨H1, H2, w478572, w836303, w678560⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < v115716 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have w450802 : v115716 1 = 1 := by simpa using w462571 1 0
  have w264404 : 0 < v115716 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have w258792 : Real.sqrt (v115716 Θ) ^ 2 = v115716 Θ := Real.sq_sqrt (hnn _)
  have w965683 : 0 ≤ Real.sqrt (v115716 Θ) := Real.sqrt_nonneg _
  have w846707 : 0 ≤ v115716 (w 2) := hnn _
  have w038255 : v115716 (w 2) ≤ 1 := w450802 ▸ hmono _ _ h2.le
  have w068834 : w875373 (1 : Γ) = 0 := by simp [w875373]; rfl
  have w650868 : v115716 Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      w088828 1 Θ one_ne_zero hΘ (by rw [w248932, w068834]) (by rw [w450802]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 w155282) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : v115716 (w (b 0)) ≤ v115716 (w (b 1)) := hmono _ _ hs
  have hBC : v115716 (w (b 1)) ≤ v115716 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : v115716 (w (b 1 / b 3)) = v115716 (w (b 1)) / v115716 (w (b 3)) := by rw [map_div₀, w157548]
  have w417284 : v115716 Θ ≤ v115716 (w (b 1)) / v115716 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < v115716 (w (b 1)) / v115716 (w (b 3)) := div_pos hB hC
  have hm1 : v115716 (w (b 1)) / v115716 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ v115716 (w (b 0)) / v115716 (w (b 1)) := (div_pos hA hB).le
  have w350689 : v115716 (w (b 0)) / v115716 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have w833854 := hmono _ _ w478572
  simp only [map_mul, map_div₀, map_pow, hmul, w157548, w462571, hmax] at w833854
  have w404670 : 0 ≤ v115716 (w (w563421 D b)) := hnn _
  refine ⟨by rw [w258792]; exact w417284, ?_, ?_, ?_, ?_, ?_⟩
  · have w413863 := hmono _ _ H2
    simp only [hmul, w462571, hmax] at w413863
    rw [← w258792] at w413863
    exact w851242 _ _ _ w846707 w965683 w413863
  · have w169137 : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have w472891 : wt w b ^ 4 =
        v115716 (w (b 0)) / v115716 (w (b 1)) * (v115716 (w (b 1)) / v115716 (w (b 3))) ^ 2 := by
      have e1 : ((v115716 (w (b 0)) * v115716 (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          v115716 (w (b 0)) * v115716 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (v115716 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = v115716 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have w694113 : (v115716 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = v115716 (w (b 3)) ^ 2 := by
        calc _ = ((v115716 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, w694113]
      field_simp
    have key := w130806 _ _ _ (v115716 (w 2) ^ 7 * (Real.sqrt (v115716 Θ) ^ 2) ^ 4)
      ((Real.sqrt (v115716 Θ) ^ 2) ^ 7) ha0 w350689 hm0 hm1 w404670 (by positivity) (by positivity)
      (by rw [w258792]; exact w833854)
    rw [← w472891] at key
    apply w851242 _ _ _ w846707 w965683
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * v115716 (w (w563421 D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * v115716 (w (w563421 D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have w600539 := hmono _ _ w836303
    simp only [map_mul, map_pow, hmul, w462571, hmax] at w600539
    exact w600539
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at w833854
    by_contra hc
    have h1 : 1 ≤ v115716 (w (w563421 D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have w874173 : v115716 Θ ^ 3 ≤ (v115716 (w (b 1)) / v115716 (w (b 3))) ^ 3 := pow_le_pow_left₀ w264404.le w417284 3
    have hP : v115716 (w 2) ^ 7 * v115716 Θ ^ 4 / (v115716 (w (b 1)) / v115716 (w (b 3))) ^ 3 < 1 := by
      calc v115716 (w 2) ^ 7 * v115716 Θ ^ 4 / (v115716 (w (b 1)) / v115716 (w (b 3))) ^ 3
          ≤ v115716 (w 2) ^ 7 * v115716 Θ ^ 4 / v115716 Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) w874173
        _ = v115716 (w 2) ^ 7 * v115716 Θ := by field_simp
        _ ≤ 1 * v115716 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ w846707 w038255) w264404.le
        _ < 1 := by rw [one_mul]; exact w650868
    have hQ : v115716 Θ ^ 7 < 1 := pow_lt_one₀ w264404.le w650868 (by norm_num)
    exact absurd (h1.trans w833854) (not_le.2 (max_lt hP hQ))
  · intro w254759
    have hw01 := hlt _ _ w254759
    simp only [hw01, ↓reduceIte] at w678560
    have hC' := (w840019 D δ b 0 hb hl).2.2.2 hb01
    have w257099 : w392675 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * w793085 D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : v115716 (w (b 1 * w793085 D δ b / lam D b)) =
        Real.sqrt (v115716 Θ) * Real.sqrt (v115716 (w (b 1)) / v115716 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← w678560, w462571, Real.sqrt_sq (hnn _)]
    rw [w257099, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem w335360 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem w283058 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem w386474 (a b : ℝ) (ha : a ≤ 1) (w055743 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb w055743 zero_le_one).trans_eq (one_mul 1)

theorem w871915 (t θ : ℝ) (w038255 : t < 1) (hθ : 0 < θ) (w663229 : θ < 1) (w846707 : 0 ≤ t) :
    0 < w927159 t θ ∧ w927159 t θ < 1 ∧ t ^ 2 ≤ w927159 t θ ∧ θ ≤ w927159 t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le w663229.le (by norm_num)
  have w852979 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), w663229,
    w846707⟩
  unfold w927159
  refine max_lt (max_lt ?_ w663229) w038255
  nlinarith [mul_le_mul_of_nonneg_left h7 w846707]

theorem w533348 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * w721339 D δ b = w392675 D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, v407895, h]
  unfold w721339 w403562 symbol lam w392675 v407895
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem w800407 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w663808 {F : Type} (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext i; fin_cases i <;> rfl

theorem w788883 {F : Type} (b : Fin 4 → F) :
    w023256 b 0 = b 2 ∧ w023256 b 1 = b 3 ∧ w023256 b 2 = b 0 ∧ w023256 b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w271562 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (w023256 b) = -lam D b := by
  have : w023256 b 1 / w023256 b 3 = (b 1 / b 3)⁻¹ := by
    simp only [w788883, inv_div]
  unfold lam
  rw [this, w800407 D _ (div_ne_zero (hb 1) (hb 3))]

theorem w216974 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [n746359, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem w733983 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : w392675 D δ U (-g) + w392675 D δ U g = δ (-g) + δ g := by
  unfold w392675; rw [map_neg]; ring

theorem w703750 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : w392675 D δ U (-1) = δ (-1) := by
  unfold w392675; simp

theorem w036332 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (w038255 : N 2 < 1) (hθ : 0 < θ) (w373074 : θ < 1)
    (w254759 : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (w038838 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ w927159 (N 2) θ * θ)
    (w731638 : ω * N (w563421 D B) ≤ w927159 (N 2) θ * θ)
    (w969539 : N (B 0 / B 1) ^ 2 * N (w721339 D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (w120277 : N (B 0) = N (B 1) → N (w563421 D B) < 1)
    (hz : ω * N (v930430 D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ w927159 (N 2) θ * θ) :
    w991617 N D δ B ω 1 (N 2) θ (w927159 (N 2) θ) ∧ w991617 N D δ (w023256 B) 1 ω (N 2) θ (w927159 (N 2) θ) := by
  obtain ⟨w532320, w578897, w666504, w634171, w663229, w846707⟩ := w871915 (N 2) θ w038255 hθ w373074 (N.nonneg 2)
  set t := N 2 with ht
  set κ := w927159 t θ with hκ
  obtain ⟨⟨w522544, hδ1, w554382⟩, hmul, w081924, w492985, hinv, -, -⟩ := w641377 D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have w347809 := hB 2
  have w789047 := hB 3
  have w961957 : κ * θ < 1 := (mul_lt_mul'' w578897 w663229 w532320.le hθ.le).trans_eq (one_mul 1)
  have w553210 : κ * θ ≤ 1 := w961957.le
  have w640335 : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with w122803
  set x1 := N (B 1) / N (B 3) with w442253
  have hx0 : 0 ≤ x0 := by positivity
  have w721737 : x0 ≤ x1 := div_le_div_of_nonneg_right w254759 n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have w293003 : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) w038838 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (w721737.trans hx1) (by norm_num)).trans w721737
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have w409676 : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left w721737 hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ w254759 (N.nonneg _)
  have w098946 : N (B 0 / B 1) * N (w721339 D δ B) ≤ 1 := by
    have w428469 : (N (B 0 / B 1) * N (w721339 D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (w721339 D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (w721339 D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := w969539
        _ ≤ 1 := max_le (pow_le_one₀ w846707 w038255.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 w428469
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have w573381 : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have w190741 : v407895 D (B 1 / B 3) = lam D B := rfl
  have w641463 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← w190741]; simp [v407895, h]
  have w186484 : w392675 D δ (B 1 / B 3) (B 1 / B 3) = 0 := w492985 _ hU (by rwa [w190741])
  have w086073 : w392675 D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * w721339 D δ B) := by
    rw [w533348 D δ B hB hl h2]; field_simp
  have w606045 : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have w679236 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have w045145 : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (w254759.trans h13) n0.le
  have w679712 : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans w553210
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (w392675 D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := w081924 (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : w392675 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (w392675 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          w392675 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - w392675 D δ (B 1 / B 3) (B 1 / B 3)) +
        (w392675 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * w392675 D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * w392675 D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * w392675 D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * w186484
    rw [key]
    have w559078 : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      w386474 _ _ hα1 (N.nonneg _) (w679236 ▸ hx1)
    refine w283058 N hN _ _ t (w283058 N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right w846707 (max_le ?_ (w679236 ▸ hx1)))
      rw [map_mul]; exact w559078
    · exact e2.trans (mul_le_of_le_one_right w846707 w559078)
    · rw [w086073, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (w721339 D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (w721339 D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ w846707
          exact w386474 _ _ (w679236 ▸ hx1) (by positivity) w098946
        _ = t := mul_one t
  have w495259 : N (w392675 D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := w081924 (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := w554382 ((B 0 + B 1) / B 3)
    have w694113 := w554382 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine w335360 N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using w694113
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : w392675 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (w392675 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - w392675 D δ (B 1 / B 3) (-1) -
          w392675 D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        w392675 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← w733983 D δ (B 1 / B 3), w703750]; ring
    rw [key, sub_eq_add_neg]
    refine w283058 N hN _ _ t
      (w283058 N hN _ _ t (w283058 N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right w846707 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact w679712
    · exact e2.trans (mul_le_of_le_one_right w846707 w679712)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl w038255.le)
  have w911673 : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right w846707 h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have w710631 : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨w821773, -, -, -⟩ := w840019 D δ B 1 hB hl
  obtain ⟨w156878, w886196⟩ := w821773 hs
  have w146135 : ∀ r, x0 * N (w563421 D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (w563421 D (w023256 B)) ≤ r := by
    intro r h1 h2'
    rw [w156878, add_div]
    refine w283058 N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have w403732 : N (w563421 D (w023256 B)) ≤ κ * θ :=
    w146135 _ ((mul_le_mul_of_nonneg_right w293003 (N.nonneg _)).trans w731638) g2
  have w817560 : N (w563421 D (w023256 B)) < 1 := lt_of_le_of_lt w403732 w961957
  have w803139 : lam D (w023256 B) ≠ 0 := by
    rw [w271562 D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, w023256 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, w731638, hz, ?_, ?_⟩, ⟨w803139, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨w120277 heq, ?_⟩
    have w984532 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [w984532, one_mul] at w098946
    rw [map_mul]; exact mul_le_of_le_one_right w846707 w098946
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, w606045, div_one]; exact w495259
    · exact w731638.trans (mul_le_mul_of_nonneg_left w663229.le w532320.le)
  · rw [one_mul]; exact w403732
  · have hif : (if N (w023256 B 0) < N (w023256 B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, w886196, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have w382981 : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have w299581 : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq w382981]; norm_num
      have w922698 : v930430 D B 1 = v930430 D B (1 / 7) + 6 / 7 * w563421 D B ^ 2 := by
        unfold v930430; linear_combination (-(w563421 D B ^ 2)) * w299581
      rw [w922698]
      calc x0 * N (v930430 D B (1 / 7) + 6 / 7 * w563421 D B ^ 2)
          ≤ x0 * max (N (v930430 D B (1 / 7))) (N (6 / 7 * w563421 D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (v930430 D B (1 / 7))) (x0 * N (6 / 7 * w563421 D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right w293003 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (w563421 D B) ^ 2) ≤ ω ^ 2 * (1 * N (w563421 D B) ^ 2) :=
                mul_le_mul w409676 (mul_le_mul_of_nonneg_right w710631 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (w563421 D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) w731638 2
            _ ≤ κ * θ := pow_le_of_le_one w640335 w553210 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right w293003 (N.nonneg _)).trans hz
  · intro _
    refine ⟨w817560, ?_⟩
    have hj := w533348 D δ (w023256 B) hBc w803139 h2
    simp only [w788883] at hj
    rw [hj, map_div₀, w606045, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [w190741])
    have w675665 : D (B 2 / B 3) / v407895 D (B 1 / B 3) = -(B 2 / B 3 * w563421 D (w023256 B)) := by
      simp only [w563421, w788883, w271562 D B hB]
      rw [w190741]; unfold v407895; field_simp
    rw [w675665, AbsoluteValue.map_neg, map_mul, w606045, one_mul] at e
    exact w335360 N hN _ _ t w495259 (e.trans (mul_le_of_le_one_right w846707 w817560.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have w984532 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [w788883]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, w984532, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [w190741])
      have w838079 : D (B 0 / B 1) / v407895 D (B 1 / B 3) = B 0 / B 1 * w563421 D B := by
        rw [w190741]; simp only [w563421]; unfold v407895; field_simp
      rw [w838079, map_mul, w984532, one_mul] at e
      have hm : N (w392675 D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [w086073, map_mul, map_mul, w984532, one_mul]
        rw [w984532, one_mul] at w098946
        exact mul_le_of_le_one_right w846707 w098946
      exact w335360 N hN _ _ t hm (e.trans (mul_le_of_le_one_right w846707 (w120277 heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [w122803, w442253, heq']
      have w310437 : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have w580022 : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero w038838 (by rw [w310437]; exact g1)
      refine w146135 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left w580022 w532320.le))
      calc x0 * N (w563421 D B) ≤ ω ^ 2 * N (w563421 D B) := mul_le_mul_of_nonneg_right w409676 (N.nonneg _)
        _ = ω * (ω * N (w563421 D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left w731638 w038838
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right w038838 w663229.le) w532320.le

theorem w565537 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem w592618 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((w859662 w u 0 = u 0 ∧ w859662 w u 1 = u 1) ∨ (w859662 w u 0 = u 1 ∧ w859662 w u 1 = u 0)) ∧
    ((w859662 w u 2 = u 2 ∧ w859662 w u 3 = u 3) ∨ (w859662 w u 2 = u 3 ∧ w859662 w u 3 = u 2)) ∧
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem w412491 {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (w226332 : ∀ g, N g = v115716 (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : v115716 (n746359 w T) = N (T 3)) (hn' : v115716 (n746359 w (w023256 T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (w023256 T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← w226332, w788883, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem w797431 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (w846707 : 0 ≤ t)
    (hθ : 0 ≤ θ) (w126816 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * v930430 D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (v930430 D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (v930430 D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (v930430 D T c)) ^ 4 = N (T 0 * T 1 * T 3 * v930430 D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right w126816 hθ)

theorem w368236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (w846707 : 0 ≤ t)
    (hθ : 0 ≤ θ) (w126816 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (w039105 : N (T 0) = N (T 1))
    (hz : N (w023256 T 0 * w023256 T 1 * w023256 T 3 *
      v930430 D (w023256 T) (if N (w023256 T 0) < N (w023256 T 1) then 1 / 7 else 1) ^ 4 /
        w023256 T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (v930430 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have w404670 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have w828013 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [w039105]; exact lt_irrefl _)))]
  simp only [w788883] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨w821773, -, -, -⟩ := w840019 D δ T 1 hT hl
  rw [(w821773 hs).2] at hz
  refine w797431 D N T hT t θ κ ω w846707 hθ w126816 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← w039105]
  field_simp

theorem w712153 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem w441238 (Θ : Γ) (hΘ : Θ ≠ 0) (w248932 : w875373 Θ = 0) (h1 : Θ < 1) : v115716 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, w088828, -, -, -, -, -⟩ := w921634
  have w068834 : w875373 (1 : Γ) = 0 := by simp [w875373]; rfl
  by_contra hc
  have w860464 : (1 : Γ) ≤ Θ :=
    w088828 1 Θ one_ne_zero hΘ (by rw [w248932, w068834]) (by rw [w012925]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt w860464 h1) (lt_irrefl _)

theorem w180240 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w559789.w897359 D u) (S : v895175 2 K F D) (L Θ : Γ)
    (hN : w439130.w165290.w582286 u S L Θ) (w512847 : w439130.w165290.w526652 u S Θ) :
    v115716 (S.w579066 2) < 1 ∧ 0 < Real.sqrt (v115716 Θ) ∧ (Real.sqrt (v115716 Θ) < 1 ∧ 0 < v115716 (S.w579066 2)) ∧
    w927159 (v115716 (S.w579066 2)) (Real.sqrt (v115716 Θ)) < 1 ∧
    ∀ b ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)],
      v115716 (S.w579066 (b 0)) ≤ v115716 (S.w579066 (b 1)) ∧ v115716 (S.w579066 (b 2)) ≤ v115716 (S.w579066 (b 3)) ∧
      w991617 (fun g => v115716 (S.w579066 g)) D S.δ0 b (wt S.w579066 b) (wt S.w579066 (w023256 b)) (v115716 (S.w579066 2))
        (Real.sqrt (v115716 Θ)) (w927159 (v115716 (S.w579066 2)) (Real.sqrt (v115716 Θ))) := by
  obtain ⟨w712224, -, w334198, w809678, w053841, hmono, -, w227261, -, w423437, -, w975674, w284335, w737539, -⟩ :=
    w921634
  obtain ⟨N, w984532, w226332⟩ := w975674 F S.w579066
  have w990265 : (fun g => v115716 (S.w579066 g)) = ⇑N := funext fun g => (w226332 g).symm
  have hδ : w755224 N S.δ0 := by have h := w284335 F S.w579066 S.δ0 S.w121116; rwa [w990265] at h
  have hle : ∀ g h : F, S.w579066 g ≤ S.w579066 h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [w226332, w226332]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact w423437 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.w342915, S.w342915]) (by rw [← w226332, ← w226332]; exact hgh)
  have hlt : ∀ g h : F, S.w579066 g < S.w579066 h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.w579066 g = S.w579066 h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have w740289 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨w262360, -, w423507, w512097, w155282, w313416, -⟩ := hN
  obtain ⟨w605702, w749585, w177808, w541422⟩ := w313416
  have w038255 : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd w740289 (not_lt.2 h')
  have w977937 : 0 < v115716 Θ := lt_of_le_of_ne (w809678 Θ) (fun h => w423507 ((w053841 Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (v115716 Θ) := Real.sqrt_pos.2 w977937
  have w599491 : Real.sqrt (v115716 Θ) ^ 2 = v115716 Θ := Real.sq_sqrt (w809678 Θ)
  have w373074 : Real.sqrt (v115716 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (w809678 Θ) (w441238 Θ w423507 w512097 w155282)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (v115716 Θ) with w794449
  obtain ⟨w532320, w578897, w666504, w634171, w663229, w846707⟩ := w871915 (N 2) θ w038255 hθ w373074 (N.nonneg 2)
  have w126816 : N 2 ≤ w927159 (N 2) θ := le_max_right _ _
  have w279899 : (2 : F) ≠ 0 := w712153 K F
  simp only [← w226332]
  refine ⟨w038255, hθ, ⟨w373074, N.pos w279899⟩, w578897, ?_⟩
  obtain ⟨w871779, w185482, w899640, w082717⟩ := w592618 S.w579066 u
  set B := w859662 S.w579066 u with w259668
  have w398832 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have w068587 : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have w293938 : B 0 + B 1 = u 0 + u 1 := by
    rcases w871779 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have w732579 : B 2 + B 3 = u 2 + u 3 := by
    rcases w185482 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have w734527 : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination w293938 + w732579 + w398832
  have w144900 : B 0 + B 1 ≠ 0 := w293938 ▸ hu.off 0 1 (by decide)
  have w579917 : B 2 + B 3 ≠ 0 := w732579 ▸ hu.off 2 3 (by decide)
  have w169180 : n746359 S.w579066 B = n746359 S.w579066 u := by
    rw [w216974, w216974]
    rcases w871779 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases w185482 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have w510697 : n746359 S.w579066 (w023256 B) = n746359 S.w579066 B := by
    rw [w216974, w216974]; simp only [w788883]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := w737539 F S.w579066 u
  have w528150 : v115716 (n746359 S.w579066 u) = N (u k) := by rw [hk, ← w226332]
  have w536209 : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← w169180]; exact (w737539 F S.w579066 B).2 j)
  have w411156 : N (B 0 + B 1) < N (u k) := by
    rw [w293938]; exact (hlt _ _).1 (hk ▸ w749585)
  have w249091 : N (B 2 + B 3) < N (u k) := by
    rw [w732579, show u 2 + u 3 = -(u 0 + u 1) by linear_combination w398832,
      AbsoluteValue.map_neg, ← w293938]
    exact w411156
  have w865359 : N (B 0) ≤ N (B 1) := (hle _ _).1 w899640
  have w261438 : N (B 2) ≤ N (B 3) := (hle _ _).1 w082717
  have w894817 : lam D B ≠ 0 := fun h => w262360 (by rw [← w605702, h, map_zero])
  obtain ⟨w019127, -⟩ := w512847
  have w509380 : v115716 (w476996 D S.w579066 u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ w019127
    rw [w712224, w334198, w334198, ← w226332, ← w599491] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold w476996 at w509380
  have w172686 : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← w528150, ← w169180, w216974, w227261, w227261, w227261, ← w226332, ← w226332, ← w226332, ← w226332]
  have w278404 : lam D (w023256 B) ≠ 0 := by
    rw [w271562 D B w068587]; exact neg_ne_zero.2 w894817
  have w440511 : ∀ i, w023256 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [w068587 2, w068587 3, w068587 0, w068587 1]
  have w407115 : ∑ i, w023256 B i = 0 := by
    rw [Fin.sum_univ_four] at w734527 ⊢
    simp only [w788883]
    linear_combination w734527
  have hmem : ∀ b, b ∈ [B, w023256 B] → b = B ∨ b = w023256 B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := w565537 N w984532 (B 2) (B 3) _ w261438 w249091 hc
    have w803544 : S.w579066 (u 2) = S.w579066 (u 3) := by
      rw [heqv]
      rcases w185482 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true w803544))] at w509380
    have hn : v115716 (n746359 S.w579066 B) = N (B 3) := by rw [w169180, w528150, hc]
    have hn' : v115716 (n746359 S.w579066 (w023256 B)) = N (B 3) := by rw [w510697, hn]
    obtain ⟨w038838, hω, hwc⟩ := w412491 S.w579066 N w226332 B w068587 hn hn' h23
    have hz := w797431 D N B w068587 (N 2) θ _ _ w846707 hθ.le w126816 hω h23 _
      (by unfold w574720 at w509380; simp only [← w226332, hlt] at w509380; exact w509380)
    have h3 : S.w579066 (B 3) = n746359 S.w579066 B :=
      le_antisymm ((w737539 F S.w579066 B).2 3) (by rw [w169180, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, w731638, w969539, w120277, -⟩ :=
      w970892 D S.w579066 S.δ0 B Θ w068587 w144900 w894817 w740289 w423507 w155282 w279899 w899640 h3 w177808 w512097
    simp only [← w226332] at g1 g2 w731638 w969539 w120277
    have w359813 := w036332 D N w984532 S.δ0 hδ B w734527 w068587 w894817 w279899 θ (wt S.w579066 B) w038255 hθ w373074
      w865359 (hc ▸ w536209 1) h23 w038838 hω g1 g2 w731638 w969539 w120277 hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨w865359, w261438, by rw [hwc]; exact w359813.1⟩
    · exact ⟨w261438, w865359, by rw [w663808, hwc]; exact w359813.2⟩
  ·
    have w806682 : N (B 1) = N (u k) := by
      have w304552 : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [w172686, max_eq_right w261438, max_eq_right (le_max_of_le_left w865359)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [w304552, h]
      · exact absurd (w304552.trans h).symm hc
    have w254759 : N (B 0) = N (B 1) := w565537 N w984532 (B 0) (B 1) _ w865359 w411156 w806682
    set T := w023256 B with w416322
    have w741865 : N (T 2) = N (T 3) := w254759
    have hn : v115716 (n746359 S.w579066 T) = N (T 3) := by rw [w510697, w169180, w528150]; exact w806682.symm
    have hn' : v115716 (n746359 S.w579066 (w023256 T)) = N (T 3) := by
      rw [w663808, w169180, w528150]; exact w806682.symm
    obtain ⟨w038838, hω, hwc⟩ := w412491 S.w579066 N w226332 T w440511 hn hn' w741865
    rw [w663808] at hwc
    have hz : wt S.w579066 T * N (v930430 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        w927159 (N 2) θ * θ := by
      by_cases w803544 : S.w579066 (u 2) = S.w579066 (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true w803544))] at w509380
        have w039105 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at w803544
          rcases w185482 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact w803544
          · rw [h2, h3]; exact w803544.symm
        have e : w859662 S.w579066 u = w023256 T := (w663808 B).symm
        rw [e] at w509380
        unfold w574720 at w509380
        simp only [← w226332, hlt] at w509380
        exact w368236 D S.δ0 N T w440511 w407115 w278404 (N 2) θ _ _ w846707 hθ.le w126816 hω
          w741865 w039105 w509380
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false w803544))] at w509380
        unfold w574720 at w509380
        simp only [← w226332, hlt] at w509380
        exact w797431 D N T w440511 (N 2) θ _ _ w846707 hθ.le w126816 hω w741865 _ w509380
    have h3 : S.w579066 (T 3) = n746359 S.w579066 T :=
      le_antisymm ((w737539 F S.w579066 T).2 3)
        (by rw [w510697, w169180, hk]; exact (hle _ _).2 w806682.ge)
    obtain ⟨g1, g2, w731638, w969539, w120277, -⟩ :=
      w970892 D S.w579066 S.δ0 T Θ w440511 w579917 w278404 w740289 w423507 w155282 w279899 w082717 h3 w541422 w512097
    simp only [← w226332] at g1 g2 w731638 w969539 w120277
    have w359813 := w036332 D N w984532 S.δ0 hδ T w407115 w440511 w278404 w279899 θ (wt S.w579066 T) w038255 hθ
      w373074 w261438 ((w536209 3).trans w806682.ge) w741865 w038838 hω g1 g2 w731638 w969539 w120277 hz
    rw [w663808] at w359813
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨w865359, w261438, by rw [hwc]; exact w359813.2⟩
    · exact ⟨w261438, w865359, by rw [w663808, hwc]; exact w359813.1⟩

theorem w485260 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [w875373, ← WithZero.coe_mul]
  ring

theorem w554877 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (x y : F) (h : S.w579066 x < S.w579066 y) : v115716 (S.w579066 x) < v115716 (S.w579066 y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := w921634
  have hy : S.w579066 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.w579066 x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.w342915, S.w342915]) hc) (not_le.2 h)

theorem w334648 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : n746359 w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem w701228 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := w921634
  have hpos : 0 < v115716 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, w334648 w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem w234844 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (w023256 u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : w023256 u 1 = u 3 := rfl
  have w694113 : w023256 u 3 = u 1 := rfl
  simp only [lam, v407895]
  rw [e1, w694113]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem w019382 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u) (hM : w492574 u S) : ∀ i, S.w579066 (u i) = n746359 S.w579066 u := by
  have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact w254759
  have pair : ∀ a b : F, S.w579066 (a + b) < n746359 S.w579066 u → S.w579066 a = n746359 S.w579066 u →
      S.w579066 b = n746359 S.w579066 u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra w713276
  push Not at w713276
  obtain ⟨k, hk⟩ := w713276
  have key : (S.w579066 (u 0) = n746359 S.w579066 u ∨ S.w579066 (u 1) = n746359 S.w579066 u) →
      (S.w579066 (u 2) = n746359 S.w579066 u ∨ S.w579066 (u 3) = n746359 S.w579066 u) → False := by
    intro h1 h2
    have a0 : S.w579066 (u 0) = n746359 S.w579066 u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.w579066 (u 1) = n746359 S.w579066 u := pair _ _ w254759 a0
    have a2 : S.w579066 (u 2) = n746359 S.w579066 u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.w579066 (u 3) = n746359 S.w579066 u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.w579066 (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have w143865 : n746359 S.w579066 u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.w579066 x < n746359 S.w579066 u → S.w579066 (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm w143865))]
    exact hx
  by_cases hjn : S.w579066 (u j) = n746359 S.w579066 u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.w579066 (u j + u i) < n746359 S.w579066 u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact w254759
          | exact h23
          | (rw [add_comm]; exact w254759)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ j))
      hjn)

theorem w766922 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.w579066 (b i) = m) :
    w875373 (w822701 D S.w579066 δ b) = 0 ∧ v115716 (w822701 D S.w579066 δ b) = v115716 (S.w579066 (w281531 D δ b 0)) ^ 4 := by
  obtain ⟨hmul, w157548, w462571, hnn, hz, -⟩ := w921634
  have hpos : 0 < v115716 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.w579066 (b 0) < S.w579066 (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := w334648 S.w579066 b m hb
  refine ⟨?_, ?_⟩
  · unfold w822701
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.w342915 _
  · unfold w822701
    rw [if_neg hc, hnA, w157548, w462571, map_mul, map_mul, map_pow, hmul, hmul, w462571, hb 0, hb 1]
    field_simp

theorem w349842 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w559789.w897359 D u) (S : v895175 2 K F D) (L Θ : Γ)
    (hN : w439130.w165290.w582286 u S L Θ) (w512847 : w439130.w165290.w526652 u S Θ) :
    w492574 u S → S.w579066 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.w579066 S.δ0 u := by
  intro hM
  have w595136 := hN
  obtain ⟨-, -, w423507, w512097, w155282, ⟨-, w254759, w177808, -⟩, -⟩ := w595136
  obtain ⟨hmul, -, w462571, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := w921634
  obtain ⟨w403459, hna, w606045⟩ := habs F S.w579066
  have w264725 := w019382 S u hu.eq hu.ne w254759 hM
  have w896373 : ∀ i, S.w579066 (w023256 u i) = n746359 S.w579066 u := by
    intro i
    fin_cases i <;> simp [w023256, w264725]
  have w066416 : w859662 S.w579066 u = u := by simp [w859662, w264725]
  have w051031 : w859662 S.w579066 (w023256 u) = w023256 u := by simp [w859662, w896373]
  have w143865 : n746359 S.w579066 u ≠ 0 := by
    rw [← w264725 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨w038255, w965683, w373074, w169478, hb⟩ := w180240 K F D u hu S L Θ hN w512847
  rw [w066416] at hb w177808
  obtain ⟨-, -, w240064⟩ := hb u (by simp)
  obtain ⟨-, -, w873088⟩ := hb (w023256 u) (by simp)
  rw [w701228 S.w579066 u _ w143865 w264725] at w240064
  rw [w701228 S.w579066 (w023256 u) _ w143865 w896373] at w873088
  obtain ⟨w605702, htA, -, -, -⟩ := w240064
  obtain ⟨-, w348573, w379563, -, -⟩ := w873088
  have hc' : ¬ v115716 (S.w579066 (w023256 u 0)) < v115716 (S.w579066 (w023256 u 1)) := by
    rw [w896373, w896373]
    exact lt_irrefl _
  simp only [one_mul] at htA w348573 w379563
  rw [if_neg hc'] at w379563
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, w257099⟩ := w970892 D S.w579066 S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    w605702 h2 w423507 w155282 (w712153 K F) (by rw [w264725, w264725]) (w264725 3) w177808 w512097
  have w528150 : v115716 (n746359 S.w579066 u) ≠ 0 := fun h => w143865 ((hz _).1 h)
  have w877753 := w257099 (w554877 S _ _ (by rw [w264725 1]; exact w254759))
  rw [w264725 1, w264725 3, div_self w528150, Real.sqrt_one, mul_one] at w877753
  have w692944 : w755224 w403459 S.δ0 := by
    have h := hap F S.w579066 S.δ0 S.w121116
    rwa [show (fun g => v115716 (S.w579066 g)) = ⇑w403459 from funext fun g => (w606045 g).symm] at h
  have hD := w936757 D w403459 hna S.δ0 w692944 u hu.eq hu.ne (fun i => by rw [w606045, w606045, w264725, w264725])
    w605702
  simp only [← w606045] at htA w348573 w379563 hsG w877753 w373074 w169478 w038255
  set θ := Real.sqrt (v115716 Θ) with w606571
  set κ := w927159 (w403459 2) θ with w493070
  have w336326 : 0 ≤ κ := le_trans w965683.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have w846707 : 0 < w403459 2 := w373074.2
  have w663229 : θ < 1 := w373074.1
  have w315482 : κ * θ < 1 := by nlinarith
  have w591923 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, w403459 (-x) = w403459 x := fun x => AbsoluteValue.map_neg w403459 x
  have hsub : ∀ x y r, w403459 x ≤ r → w403459 y ≤ r → w403459 (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have w442948 : ∀ x y r, w403459 x < r → w403459 y < r → w403459 (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have w223204 : w403459 (D (w563421 D (w023256 u)) / lam D u) ≤ κ * θ := by
    have e : D (w563421 D (w023256 u)) / lam D u =
        -(v930430 D (w023256 u) 1 - w563421 D (w023256 u) - w563421 D (w023256 u) ^ 2) := by
      rw [v930430, w234844 D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ w379563 w348573) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [w403459.nonneg (w563421 D (w023256 u))]
  have hU : w403459 (u 1 / u 3) = 1 := by
    rw [map_div₀, w606045, w606045, w264725, w264725, div_self w528150]
  have hc1 : w403459 (1 + w563421 D u + w563421 D (w023256 u)) = 1 := by
    have w242314 : w403459 (w563421 D u + w563421 D (w023256 u)) < w403459 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA w348573)) w315482
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg w242314 hna, AbsoluteValue.map_one]
  set Y := w281531 D S.δ0 u 0 with w850221
  set Y' := w281531 D S.δ0 (w023256 u) 0 with w802602
  set M := w392675 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with w357003
  have hY : w403459 2 * θ ≤ max (w403459 Y) (w403459 Y') := by
    by_contra hcon
    push Not at hcon
    have w722820 := lt_of_le_of_lt (le_max_left _ _) hcon
    have w594193 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + w563421 D u + w563421 D (w023256 u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + w563421 D u + w563421 D (w023256 u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : w403459 ((1 + w563421 D u + w563421 D (w023256 u)) * M) < w403459 2 * θ := by
      rw [e]
      refine w442948 _ _ _ (w442948 _ _ _ (w442948 _ _ _ ?_ w594193) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact w722820
      · rw [AbsoluteValue.map_mul]
        have h3 : w403459 (Y + Y') < w403459 2 * θ := (hna _ _).trans_lt (max_lt w722820 w594193)
        have hs1 : w403459 ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans w315482.le
        calc _ ≤ 1 * w403459 (Y + Y') := mul_le_mul_of_nonneg_right hs1 (w403459.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ w846707)
        exact (max_le (max_le htA w348573) (max_le hsG w223204)).trans_lt w591923
    rw [AbsoluteValue.map_mul, hc1, one_mul, w877753] at hlt
    exact lt_irrefl _ hlt
  have w003997 := w766922 D S S.δ0 u _ w143865 w264725
  have hya := w766922 D S S.δ0 (w023256 u) _ w143865 w896373
  have w315725 : w580876 D S.w579066 S.δ0 u = max (w822701 D S.w579066 S.δ0 u) (w822701 D S.w579066 S.δ0 (w023256 u)) := by
    simp only [w580876, w680947, w066416, w051031]
  have w404670 : 0 ≤ w403459 2 * θ := mul_nonneg w846707.le w965683.le
  have w412465 : (w403459 2 * θ) ^ 4 ≤ v115716 (w580876 D S.w579066 S.δ0 u) := by
    rw [w315725, hmax, w003997.2, hya.2, ← w606045, ← w606045]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ w404670 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ w404670 h 4).trans (le_max_right _ _)
  have w220036 : v115716 (S.w579066 2 ^ 4 * Θ ^ 2) = (w403459 2 * θ) ^ 4 := by
    rw [hmul, w462571, w462571, ← w606045, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, w606571,
      Real.sq_sqrt (hnn Θ)]
  have w603466 : 0 < (w403459 2 * θ) ^ 4 := pow_pos (mul_pos w846707 w965683) 4
  have w262360 : S.w579066 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at w220036
    linarith
  have w221876 : w580876 D S.w579066 S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at w412465
    linarith
  have w798216 : w875373 (S.w579066 2 ^ 4 * Θ ^ 2) = 0 := by
    have w739633 : S.w579066 2 ^ 4 ≠ 0 := left_ne_zero_of_mul w262360
    rw [w485260 _ _ w739633 (pow_ne_zero _ w423507), ← map_pow, S.w342915, pow_two,
      w485260 _ _ w423507 w423507, w512097]
    rfl
  have w553133 : w875373 (w580876 D S.w579066 S.δ0 u) = 0 := by
    rw [w315725]
    rcases max_choice (w822701 D S.w579066 S.δ0 u) (w822701 D S.w579066 S.δ0 (w023256 u)) with h | h <;> rw [h]
    · exact w003997.1
    · exact hya.1
  exact hle _ _ w262360 w221876 (by rw [w798216, w553133]) (w220036 ▸ w412465)

theorem w386110 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem w438781 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have w376869 : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le w376869.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem w114652 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem w849038 (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem w000334 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem w679058 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem w202695 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : w755224 N δ)
    (w472162 : w755224 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (w254759 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (w038255 : t < 1) (hθ : 0 < θ)
    (w373074 : θ < 1 ∧ 0 < t) (w336326 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (w399353 : 0 ≤ ω')
    (hS : w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (w023256 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (w281531 D δ' (b ∘ π) c)) (κ * w737117 N D δ b ω ω' t θ) =
      max (ω * N (w281531 D δ b (w372297 N b))) (κ * w737117 N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, w100591, w386941, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have w259668 := (w641377 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have w846707 : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := w438781 N hN (by rw [ht]; exact w038255)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have w245137 : t * θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have w032394 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * w737117 N D δ b ω ω' t θ :=
    fun e X he hX => w849038 e X t θ κ ω _ hω w846707 w336326 he hX w245137
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le w254759 with hlt | heq
  · have w237831 : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have w704080 : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst w237831 w704080
    rw [if_pos hlt] at w100591
    have w924030 : w372297 N b = 1 / 7 := by unfold w372297; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, w924030]
    apply w386110 N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := w259668 b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact w032394 _ _ hB (hmax _ _ htA w100591)
  obtain ⟨w817560, w765171⟩ := w386941 heq
  rw [if_neg (not_lt.mpr heq.ge)] at w100591
  have w924030 : w372297 N b = 0 := by unfold w372297; rw [if_neg (not_lt.mpr heq.ge)]
  have w329778 : N (w563421 D b ^ 2) ≤ N (w563421 D b) := by
    rw [map_pow]; nlinarith [N.nonneg (w563421 D b)]
  have w322431 : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have w886196 : ∀ c : F, N c ≤ 1 → ω * N (v930430 D b c) ≤ κ * θ := by
    intro c hc
    have e : v930430 D b c = v930430 D b 1 + (c - 1) * w563421 D b ^ 2 := by unfold v930430; ring
    rw [e]
    have h1 : N ((c - 1) * w563421 D b ^ 2) ≤ N (w563421 D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (w563421 D b ^ 2) ≤ 1 * N (w563421 D b ^ 2) :=
            mul_le_mul_of_nonneg_right (w322431 c hc) (N.nonneg _)
        _ ≤ N (w563421 D b) := by rw [one_mul]; exact w329778
    calc ω * N (v930430 D b 1 + (c - 1) * w563421 D b ^ 2)
        ≤ ω * max (N (v930430 D b 1)) (N (w563421 D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ w100591 htA
  rw [w924030]
  rcases hπ with w237831 | ⟨w925751, -⟩
  · subst w237831
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply w386110 N hN _ _ 1 ω _ hω N.map_one
    have e : w281531 D δ' b c - 1 * w281531 D δ b 0 =
        (w281531 D δ' b c - w281531 D δ b c) + c * w563421 D b * (2 * w721339 D δ b) := by unfold w281531; ring
    rw [e]
    apply w000334 N hN _ _ ω _ hω
    · have hB := w259668 b c hφ hb hl hc1
      rw [ht] at hB
      exact w032394 _ _ hB (hmax _ _ htA (w886196 c hc1))
    · apply w032394 _ (N (w563421 D b)) _ htA
      rw [N.map_mul (c * w563421 D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (w563421 D b))) w765171
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (w563421 D b) * N (2 * w721339 D δ b) ≤ 1 * N (w563421 D b) * t := this
        _ = t * N (w563421 D b) := by ring
  · subst w925751
    have hu1 : N (1 + w563421 D b) = 1 := w114652 N hN _ w817560
    have h1t : 1 + w563421 D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨w039145, w543904⟩ := (w840019 D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have w694113 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have w605702 : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = v407895 D (b 0 / b 3) := by
        unfold lam; rw [e1, w694113]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have w326185 : v407895 D (b 0 / b 1) = w563421 D b * lam D b := by
        unfold w563421; rw [div_mul_cancel₀ _ hl]
      rw [w605702, hq, w679058 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        w326185]
      change w563421 D b * lam D b + lam D b ≠ 0
      have e : w563421 D b * lam D b + lam D b = lam D b * (1 + w563421 D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have w348573 : ω * N (w563421 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [w039145, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have w379563 : ω * N (v930430 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [w543904]
      have h1 : N (-(v930430 D b 1 / (1 + w563421 D b) ^ 3)) = N (v930430 D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (w563421 D b / (1 + w563421 D b)) ^ 2) ≤ N (w563421 D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + w563421 D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (w563421 D b ^ 2) ≤ 1 * N (w563421 D b ^ 2) :=
              mul_le_mul_of_nonneg_right (w322431 c hc1) (N.nonneg _)
          _ ≤ N (w563421 D b) := by rw [one_mul]; exact w329778
      calc ω * N (-(v930430 D b 1 / (1 + w563421 D b) ^ 3) + (c - 1) * (w563421 D b / (1 + w563421 D b)) ^ 2)
          ≤ ω * max (N (v930430 D b 1)) (N (w563421 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ w100591 htA
    have w378312 : ω * N (D (w563421 D b) / lam D b) ≤ κ * θ := by
      have e : D (w563421 D b) / lam D b = v930430 D b 0 + -w563421 D b := by unfold v930430; ring
      rw [e]
      calc ω * N (v930430 D b 0 + -w563421 D b) ≤ ω * max (N (v930430 D b 0)) (N (w563421 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (w886196 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + w563421 D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := w744399 D N hN δ hδ b 0 c hb hl w817560 hc1 (by nlinarith)
    have hB := w259668 _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply w386110 N hN _ _ (-1 / (1 + w563421 D b) ^ 2) ω _ hω hε
    have e : w281531 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + w563421 D b) ^ 2 * w281531 D δ b 0 =
        (w281531 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - w281531 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (w281531 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (w281531 D δ b 0 - 2 * w721339 D δ b * (D (w563421 D b) / (lam D b * (1 + w563421 D b)) + (0 + c) * w563421 D b)) /
            (1 + w563421 D b) ^ 2) +
        2 * w721339 D δ b * (D (w563421 D b) / (lam D b * (1 + w563421 D b)) + (0 + c) * w563421 D b) /
          (1 + w563421 D b) ^ 2 := by
      ring
    rw [e]
    apply w000334 N hN _ _ ω _ hω
    apply w000334 N hN _ _ ω _ hω
    · exact w032394 _ _ hB (hmax _ _ w348573 w379563)
    · exact w032394 _ _ hE (hmax _ _ htA w379563)
    · apply w032394 _ (max (N (D (w563421 D b) / lam D b)) (N (w563421 D b))) _ (hmax _ _ w378312 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (w563421 D b) / (lam D b * (1 + w563421 D b)) + (0 + c) * w563421 D b) ≤
          max (N (D (w563421 D b) / lam D b)) (N (w563421 D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (w563421 D b) ≤ 1 * N (w563421 D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (w563421 D b) := one_mul _
      exact mul_le_mul w765171 hX (N.nonneg _) w846707

theorem w261584 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have w456038 : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have w475049 : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le w456038 (le_max_right _ _)
  · exact max_le w475049 (le_max_right _ _)

theorem w904638 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem w720449 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact w904638 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem w633678 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem w685791 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have w376869 : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (w633678 N hN _ w376869).1
  rw [map_div₀, map_one, h7, div_one]

theorem w128128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold v407895
  rw [h]
  field_simp
  ring

theorem w243458 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (w336326 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM w336326

theorem w722814 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem w117219 {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem w986552 {F : Type} (b : Fin 4 → F) :
    w023256 b 0 = b 2 ∧ w023256 b 1 = b 3 ∧ w023256 b 2 = b 0 ∧ w023256 b 3 = b 1 := by
  simp [w023256]

theorem w784881 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * w721339 D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * w563421 D u := by
  have hl' := hl
  unfold lam v407895 at hl'
  unfold w721339 w403562 symbol w563421 lam v407895
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem w722648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (w254759 : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (w038255 : t < 1) (hθ : 0 < θ) (w336326 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (w399353 : 0 ≤ ω') (hS : w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (w023256 b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - v407895 D (b 2 / b 3) / lam D b) ∧
    N (v407895 D (b 2 / b 3) / lam D b) < 1 ∧
    w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) = w563421 D b / (1 - v407895 D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) ≤ κ * w737117 N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, w712974, w339655, w047565⟩ := hS
  obtain ⟨-, w602311, w120293, w170577, -⟩ := hS'
  obtain ⟨w009397, w067055⟩ := w047565 h23
  have ac := w986552 b
  have w169351 := w117219 b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have w492656 : N (w023256 b 0) = N (w023256 b 1) := by rw [ac.1, ac.2.1, h23]
  have w024041 := (w170577 w492656).1
  have hL' : lam D (w023256 b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, w128128 D _ _ (hb 3) (hb 1), w128128 D _ _ (hb 1) (hb 3)]
    ring
  have w348573 : w563421 D (w023256 b) = -(v407895 D (b 2 / b 3) / lam D b) := by
    unfold w563421; rw [hL', ac.1, ac.2.1, div_neg]
  have w051693 : D (v407895 D (b 2 / b 3) / lam D b) / lam D b =
      v930430 D (w023256 b) 1 + v407895 D (b 2 / b 3) / lam D b - (v407895 D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold v930430; rw [w348573, hL', map_neg, neg_div_neg_eq]; ring
  have w342501 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - v407895 D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = v407895 D (b 1 / b 2) := by
      unfold lam; rw [w169351.2.1, w169351.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, w128128 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [w128128 D _ _ (hb 1) (hb 3), w128128 D _ _ (hb 2) (hb 3)]
    ring
  have w975856 : t * θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have w605051 : w372297 N (w023256 b) = 0 := by
    unfold w372297; simp only [w492656, lt_self_iff_false, ↓reduceIte]
  have w228968 : ω' * N (w281531 D δ (w023256 b) 0) ≤ w737117 N D δ b ω ω' t θ := by
    unfold w737117; rw [w605051]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize w371273 : v407895 D (b 2 / b 3) / L = w144969 at *
  generalize hT : w563421 D b = T at *
  have w746787 : N w144969 < 1 := by rw [w348573, AbsoluteValue.map_neg] at w024041; exact w024041
  obtain ⟨hu1, -⟩ := w633678 N hN w144969 w746787
  have w713276 : 1 - w144969 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - w144969) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := w685791 N hN (ht ▸ w038255)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have w505753 : ω' * N w144969 ≤ κ * θ := by
    have := w602311; rwa [w348573, AbsoluteValue.map_neg] at this
  have w256767 : ω' * N (w144969 ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact w722814 N _ _ _ _ w399353 w505753 w746787.le
  have hz' : ω' * N (v930430 D (w023256 b) 1) ≤ κ * θ := by
    have := w120293; simp only [w492656, lt_self_iff_false, ↓reduceIte] at this; exact this
  have w669210 : ω' * N (D w144969 / L) ≤ κ * θ := by
    rw [w051693]
    exact w720449 N hN _ _ _ _ w399353 (w904638 N hN _ _ _ _ w399353 hz' w505753) w256767
  have w234689 : ∀ x, w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - w144969) ∧
      v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (v930430 D b x - T * w144969 + T * (D w144969 / L) / (1 - w144969)) / (1 - w144969) ^ 2 := by
    intro x
    have := (w840019 D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, w371273, hT] at this
    exact this w713276
  have w180060 : ω * N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(w234689 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (v930430 D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have w922698 := w712974
      simp only [he, lt_self_iff_false, ↓reduceIte] at w922698
      have w857782 := (w339655 he).1
      have e : v930430 D b x = v930430 D b 1 + T * ((x - 1) * T) := by unfold v930430; rw [hT]; ring
      rw [e]
      refine w904638 N hN _ _ _ _ hω w922698 (w722814 N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne w254759 he
      have w922698 := w712974
      simp only [hlt, ↓reduceIte] at w922698
      rw [hx', hc']; exact w922698
  have w808970 : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(w234689 x).2, map_div₀, hu2, div_one]
    refine w904638 N hN _ _ _ _ hω (w720449 N hN _ _ _ _ hω (hzb x hx)
      (w722814 N _ _ _ _ hω hSt w746787.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D w144969 / L) ≤ κ * ω' * N (D w144969 / L) :=
          mul_le_mul_of_nonneg_right w067055 (N.nonneg _)
      _ = κ * (ω' * N (D w144969 / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left w669210 w336326
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg w336326 hθ.le)
      _ = κ * θ := one_mul _
  have hF := w602501 D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, w371273]; exact w746787)
    hc1 h2
  rw [hL, w371273, hT] at hF
  have w122810 := (w641377 D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, w371273] at w122810
  have w257099 : ω' * N (w392675 D δ (b 1 / b 3) w144969) ≤ w737117 N D δ b ω ω' t θ := by
    have e : w392675 D δ (b 1 / b 3) w144969 =
        (w392675 D δ (b 1 / b 3) w144969 + w281531 D δ (w023256 b) 0) - w281531 D δ (w023256 b) 0 := by ring
    rw [e]
    refine w720449 N hN _ _ _ _ w399353 ?_ w228968
    calc ω' * N (w392675 D δ (b 1 / b 3) w144969 + w281531 D δ (w023256 b) 0)
        ≤ ω' * (t * max (N w144969) (N (D w144969 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left w122810 w399353
      _ = t * max (ω' * N w144969) (ω' * N (D w144969 / L)) := by
          rw [← mul_max_of_nonneg _ _ w399353]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le w505753 w669210) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := w975856
  have w168253 : ω * N (T * w392675 D δ (b 1 / b 3) w144969 / (1 - w144969) ^ 2) ≤
      κ * w737117 N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (w392675 D δ (b 1 / b 3) w144969) ≤ κ * ω' * N (w392675 D δ (b 1 / b 3) w144969) :=
          mul_le_mul_of_nonneg_right w067055 (N.nonneg _)
      _ = κ * (ω' * N (w392675 D δ (b 1 / b 3) w144969)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w257099 w336326
  have w826622 : ω * N (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - w281531 D δ b c / (1 - w144969) -
        T * w392675 D δ (b 1 / b 3) w144969 / (1 - w144969) ^ 2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * w737117 N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (w808970 c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w975856 w336326
  have hlast : ω * N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * w737117 N D δ b ω ω' t θ := by
    rw [mul_comm (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact w243458 N ω κ θ t _ _ _ hω w336326 hθ
      (w720449 N hN _ _ _ _ hω (w808970 c (Or.inl rfl)) w180060) w009397 w975856
  have hcc : ω * N ((w281531 D δ b c - w281531 D δ b (w372297 N b)) / (1 - w144969)) ≤
      κ * w737117 N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold w372297
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg w336326 (le_trans (mul_nonneg t0 hθ.le) w975856)
    · have he : N (b 0) = N (b 1) := le_antisymm w254759 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : w281531 D δ b c - w281531 D δ b 0 = T * (c * (2 * w721339 D δ b)) := by
        unfold w281531; rw [hT]; ring
      rw [e]
      refine w243458 N ω κ θ t _ _ _ hω w336326 hθ hSt ?_ w975856
      rw [map_mul]
      calc N c * N (2 * w721339 D δ b) ≤ 1 * t := mul_le_mul hc1 (w339655 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨w342501, w746787, (w234689 0).1, w808970, ?_⟩
  have e : w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - w281531 D δ b (w372297 N b) / (1 - w144969) =
      (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - w281531 D δ b c / (1 - w144969) -
        T * w392675 D δ (b 1 / b 3) w144969 / (1 - w144969) ^ 2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (w281531 D δ b c - w281531 D δ b (w372297 N b)) / (1 - w144969) +
      T * w392675 D δ (b 1 / b 3) w144969 / (1 - w144969) ^ 2 +
      w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact w904638 N hN _ _ _ _ hω (w904638 N hN _ _ _ _ hω
    (w904638 N hN _ _ _ _ hω w826622 hcc) w168253) hlast

theorem w603418 {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem w916624 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : w755224 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (w667311 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - v407895 D (b 2 / b 3) / lam D b) = w563421 D b)
    (w857782 : N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * w721339 D δ b) ≤ t)
    (hm : N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have w169351 := w117219 b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := w784881 D δ b hb hl h2
  have e2 := w784881 D δ _ hb2 w667311 h2
  rw [w169351.1, w169351.2.1, w169351.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam v407895 at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have w257099 : w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (v407895 D (b 2 / b 3) / lam D b) := by
    unfold w392675 lam v407895
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * w721339 D δ b +
      w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, w257099, ← hT]
    linear_combination w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have w148147 : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem w131288 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : w755224 N δ)
    (w472162 : w755224 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (w254759 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (w038255 : t < 1) (hθ : 0 < θ)
    (w373074 : θ < 1 ∧ 0 < t) (w336326 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (w399353 : 0 ≤ ω')
    (hS : w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (w023256 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (w281531 D δ' (b ∘ π) c)) (κ * w737117 N D δ b ω ω' t θ) =
      max (ω * N (w281531 D δ b (w372297 N b))) (κ * w737117 N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := w685791 N hN (ht ▸ w038255)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have w975856 : t * θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨w342501, w746787, w508649, w808970, w359813⟩ :=
    w722648 D N hN δ hδ b hb w254759 t θ κ ω ω' ht w038255 hθ w336326 hκ hω w399353 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := w633678 N hN _ w746787
  have w713276 : 1 - v407895 D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have w667311 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [w342501]; exact mul_ne_zero hl w713276
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have w701337 : N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (w563421 D b) := by
    rw [w508649, map_div₀, hu1, div_one]
  have w938431 : ω * N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [w701337]; exact hS.2.1
  have w515378 := (w641377 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, w038815, -⟩
  · have w032394 : ω * N (w281531 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) ≤ κ * w737117 N D δ b ω ω' t θ := by
      have e : w281531 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b) =
          (w281531 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine w904638 N hN _ _ _ _ hω ?_ w359813
      calc _ ≤ ω * (t * max (N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (w515378 _ c hφ hb2 w667311 hc1) hω
        _ = t * max (ω * N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le w938431 (w808970 c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left w975856 w336326
    rw [w261584 N hN ω _ _ _ hω w032394, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have w169351 := w117219 b
    have w246574 := w603418 b
    have w944431 : N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := w701337 ▸ (hS.2.2.2.1 w038815).1
    obtain ⟨-, hv1⟩ := w633678 N hN _ w944431
    have hne1 : 1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have w291978 : N ((1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have w221389 := (w840019 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 w667311).2.1 hne1
    have w618225 : ω * N (v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      w808970 1 (Or.inr ⟨w038815, by simp⟩)
    have hq : ω * N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact w938431
    have w516914 : N (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact w944431.le
    have w672386 : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have w833246 : ω * N (v930430 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [w221389.2]
      refine w904638 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact w618225
      · rw [show (c - 1) * (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine w722814 N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have w123747 : ω * N (w563421 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [w221389.1, AbsoluteValue.map_neg]; exact hq
    have w491648 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          v407895 D (b 0 / b 2) := by unfold lam; rw [w246574.1, w246574.2]
      have e2 : w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          v407895 D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold w563421; rw [w169351.1, w169351.2.1]
      have w694113 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = v407895 D (b 1 / b 2) := by
        unfold lam; rw [w169351.2.1, w169351.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ w667311, w694113, w128128 D _ _ (hb 0) (hb 2),
        w128128 D _ _ (hb 1) (hb 2), w128128 D _ _ (hb 0) (hb 1)]
      ring
    have w220168 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [w491648]; exact mul_ne_zero w667311 hne1
    have w924906 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      w916624 D N hN δ hδ b hb t ht hl w667311 (by rw [w508649, div_mul_cancel₀ _ w713276])
        w944431.le (hS.2.2.2.1 w038815).2 (hS.2.2.2.2 h23).1
    have hE := w744399 D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 w667311 w944431 hc1
      (N.pos h2)
    have w751357 : ω * N (D (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine w904638 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            v930430 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) * w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold v930430; ring
        rw [e]
        exact w720449 N hN _ _ _ _ hω (w720449 N hN _ _ _ _ hω w618225 w938431)
          (w722814 N _ _ _ _ hω w938431 w944431.le)
      · rw [mul_comm (c + c)]
        refine w722814 N _ _ _ _ hω w938431 ((hN _ _).trans (max_le hc1 hc1))
    have w032394 : ω * N (w281531 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) /
          (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * w737117 N D δ b ω ω' t θ := by
      have e : w281531 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) /
            (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (w281531 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            w281531 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (w281531 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (w281531 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            w281531 D δ b (w372297 N b) / (1 - v407895 D (b 2 / b 3) / lam D b)) /
              (1 + w563421 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have w387345 : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * w737117 N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left w975856 w336326
      refine w720449 N hN _ _ _ _ hω (w904638 N hN _ _ _ _ hω
        (w904638 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact w387345 _ _ _ (w515378 _ c hφ w924906 w220168 hc1) w123747 w833246
      · exact w387345 _ _ _ hE w938431 w833246
      · rw [map_div₀, w291978, div_one, mul_comm (2 * w721339 D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact w243458 N ω κ θ t _ _ _ hω w336326 hθ w751357 hj2 w975856
      · rw [map_div₀, w291978, div_one]; exact w359813
    rw [w261584 N hN ω _ _ _ hω w032394, map_div₀, w291978, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem w511384 {F : Type} (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext i; fin_cases i <;> rfl

theorem w907164 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w859662 w (w023256 b) = w023256 (w859662 w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h3, Equiv.swap_apply_def]

theorem w018492 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), w859662 w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), w023256 (w859662 w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), w859662 w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : w023256 (w859662 w v) =
      w859662 w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [w023256, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem w370929 {F : Type} [Field F] (w : Valuation F Γ) (w088828 : ∀ g, w875373 (w g) = 0)
    (a b : F) : w a < w b ↔ v115716 (w a) < v115716 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, w423437, -⟩ := w921634
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (w423437 _ _ hb ha (by rw [w088828, w088828]) hc) (not_le.mpr hab)

theorem w238335 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [w859662, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem w349689 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem w934694 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := w921634
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem w084109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    v115716 (w822701 D w δ v) =
      (wt w v * v115716 (w (w281531 D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, w157548, w462571, h0, -⟩ := w921634
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (n746359 w v)
  have e1 : ((v115716 (w (v 0)) * v115716 (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = v115716 (w (v 0)) * v115716 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (v115716 (n746359 w v) ^ (1 / 2 : ℝ)) ^ 4 = v115716 (n746359 w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold w822701 wt
  rw [w157548, map_mul, map_mul, map_pow, hmul, hmul, w462571, w462571, mul_pow, div_pow, e1, e2]
  ring

theorem w157324 {F : Type} [Field F] (w w' : Valuation F Γ)
    (w240261 : ∀ g, v115716 (w' g) = v115716 (w g)) (w088828 : ∀ g, w875373 (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), w859662 w' b = w859662 w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)) ∧
          v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := w921634
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [w240261, w240261]; exact (w370929 w w088828 _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      v115716 (w (b i)) = v115716 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [w240261, w240261] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have w860464 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have w977972 := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972], Or.inl (Or.inl rfl)⟩
    · by_cases w977972 : w' (b 3) < w' (b 2)
      · have e := hB _ _ w977972 h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972], Or.inl (Or.inl rfl)⟩
  · by_cases w860464 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ w860464 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have w977972 := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases w977972 : w' (b 3) < w' (b 2)
        · have e := hB _ _ w977972 h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1],
              by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have w977972 := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972], Or.inl (Or.inl rfl)⟩
      · by_cases w977972 : w' (b 3) < w' (b 2)
        · have e := hB _ _ w977972 h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, w860464, h3, w977972],
            Or.inl (Or.inl rfl)⟩

theorem w574476 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (w240261 : ∀ g, v115716 (w' g) = v115716 (w g)) (w088828 : ∀ g, w875373 (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)) ∧
          v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∧
      v115716 (w822701 D w' δ' (w859662 w' b)) = (wt w (w859662 w b) * v115716 (w (w281531 D δ' (w859662 w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := w921634
  obtain ⟨π, w601777, hπ⟩ := w157324 w w' w240261 w088828 b
  have hs' := (w238335 w' b).1
  rw [w601777] at hs'
  set B := w859662 w b with w332491
  have w221939 : v115716 (w' (B (π 0))) * v115716 (w' (B (π 1))) = v115716 (w (B 0)) * v115716 (w (B 1)) := by
    rw [w240261, w240261]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have w833669 : v115716 (n746359 w' (B ∘ π)) = v115716 (n746359 w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, w240261]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← w240261]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [w833669]; simp only [Function.comp_apply]; rw [w221939]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg v115716 heq
      rw [w240261, w240261] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [w601777, w084109, hwt, w240261]


theorem w350246 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w559789.w897359 D u) (S : v895175 2 K F D) (L Θ : Γ)
    (hN : w439130.w165290.w582286 u S L Θ) (w512847 : w439130.w165290.w526652 u S Θ) :
    ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ Y < max (w580876 D S.w579066 S.δ0 u) (S.w579066 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, w023256 u],
        w553964 (max (w680947 D (S.w d) (S.δ d) b) Y) = w553964 (max (w680947 D S.w579066 S.δ0 b) Y) := by
  obtain ⟨hmul, -, w462571, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, w254445⟩ := w921634
  obtain ⟨w038255, hθ, w373074, hκ, hH⟩ := w180240 K F D u hu S L Θ hN w512847
  obtain ⟨N, w653920, w226332⟩ := habs F S.w579066
  set t := v115716 (S.w579066 2) with w467053
  set θ := Real.sqrt (v115716 Θ) with w394272
  set κ := w927159 t θ with w615772
  have w945698 : (⇑N : F → ℝ) = fun g => v115716 (S.w579066 g) := funext w226332
  have ht : N 2 = t := w226332 2
  have w217079 : 0 < t := w373074.2
  have w498617 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have w522544 : w755224 N S.δ0 := by rw [w945698]; exact happ F S.w579066 S.δ0 S.w121116
  have w285423 : ∀ d, w755224 N (S.δ d) := fun d => by
    have e : (fun g => v115716 (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (w254445 K F D S d g).trans (w226332 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have w366310 : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := w921634.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [w226332, Nat.cast_ofNat] using e
  have w924030 : ∀ B : Fin 4 → F,
      w372297 (⇑N) B = if S.w579066 (B 0) < S.w579066 (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold w372297; rw [w226332, w226332]; exact if_congr (w370929 S.w579066 S.w342915 _ _).symm rfl rfl
  have w817746 : ∀ b, v115716 (w680947 D S.w579066 S.δ0 b) = (wt S.w579066 (w859662 S.w579066 b) *
      N (w281531 D S.δ0 (w859662 S.w579066 b) (w372297 (⇑N) (w859662 S.w579066 b)))) ^ 4 := fun b => by
    rw [w924030, w226332]; exact w084109 D S.w579066 S.δ0 (w859662 S.w579066 b)
  simp only [← w226332] at hH
  have w774246 := hH (w859662 S.w579066 u) (by simp)
  have w627908 := hH (w023256 (w859662 S.w579066 u)) (by simp)
  have w168253 := w511384 (w859662 S.w579066 u)
  rw [w168253] at w627908
  obtain ⟨w229605, w406952⟩ : ∃ M, M = w737117 N D S.δ0 (w859662 S.w579066 u) (wt S.w579066 (w859662 S.w579066 u))
      (wt S.w579066 (w023256 (w859662 S.w579066 u))) t θ := ⟨_, rfl⟩
  have w931902 : 0 < w229605 := by
    rw [w406952]; simp only [w737117]; exact lt_of_lt_of_le (mul_pos w217079 hθ) (le_max_left _ _)
  have w544922 : 0 ≤ κ * w229605 := (mul_pos w498617 w931902).le
  have key : ∀ B ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)], ∀ b, w859662 S.w579066 b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ v115716 (w680947 D (S.w d) (S.δ d) b) = (wt S.w579066 B * X) ^ 4 ∧
        max (wt S.w579066 B * X) (κ * w229605) =
          max (wt S.w579066 B * N (w281531 D S.δ0 B (w372297 (⇑N) B))) (κ * w229605) := by
    intro B hB b w224255 d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := w018492 S.w579066 u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have w156631 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have w828552 : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        w991617 N D S.δ0 B (wt S.w579066 B) (wt S.w579066 (w023256 B)) t θ κ ∧
        w991617 N D S.δ0 (w023256 B) (wt S.w579066 (w023256 B)) (wt S.w579066 B) t θ κ ∧
        w737117 N D S.δ0 B (wt S.w579066 B) (wt S.w579066 (w023256 B)) t θ = w229605 := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨w774246.1, w774246.2.1, w774246.2.2, w627908.2.2, w406952.symm⟩
      · rw [w168253]
        refine ⟨w627908.1, w627908.2.1, w627908.2.2, w774246.2.2, ?_⟩
        rw [w406952]; simp only [w737117, w168253]; congr 1; exact max_comm _ _
    obtain ⟨w254759, h23, hS, hS', w975856⟩ := w828552
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      w574476 D S.w579066 (S.w d) (w254445 K F D S d) S.w342915 (S.δ d) b
    rw [w224255] at hπ hc hy
    refine ⟨N (w281531 D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← w226332] at hy; exact hy
    · rw [← w975856]
      simp only [← w226332] at hπ hc
      rcases hπ with hπ | hπ
      · exact w202695 D N w653920 S.δ0 (S.δ d) w522544 (w285423 d) (w366310 d) B hs w156631 w254759 h23 t θ κ _ _
          ht w038255 hθ w373074 w498617.le hκ
          (w934694 _ _) (w934694 _ _) hS hS' π hπ c hc
      · exact w131288 D N w653920 S.δ0 (S.δ d) w522544 (w285423 d) (w366310 d) B hs w156631 w254759 h23 t θ κ _ _
          ht w038255 hθ w373074 w498617.le hκ (w934694 _ _) (w934694 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact w217079))
  obtain ⟨Y, w597482, w691647, w774199⟩ := hex ((κ * w229605) ^ 4) (pow_pos (mul_pos w498617 w931902) 4)
  have w713276 : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact w597482 (le_antisymm e zero_le)
  refine ⟨Y, w597482, w691647, ?_, ?_⟩
  · apply hlt
    have hΘ : v115716 Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [w580876]
    rw [w774199, hmax, hmax, w817746, w817746, w907164,
      hmul, w462571, w462571, hΘ, w349689 _ _ (mul_nonneg (w934694 _ _) (N.nonneg _))
        (mul_nonneg (w934694 _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      w349689 _ _ (le_max_of_le_left (mul_nonneg (w934694 _ _) (N.nonneg _)))
        (mul_pos w217079 hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.w579066 (w859662 S.w579066 u) *
        N (w281531 D S.δ0 (w859662 S.w579066 u) (w372297 (⇑N) (w859662 S.w579066 u))))
        (wt S.w579066 (w023256 (w859662 S.w579066 u)) *
          N (w281531 D S.δ0 (w023256 (w859662 S.w579066 u)) (w372297 (⇑N) (w023256 (w859662 S.w579066 u)))))) = w229605 := by
      rw [w406952]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos w931902 4) (pow_lt_one₀ w498617.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (w713276 _) (w713276 _)).mpr
    have hb' : w859662 S.w579066 b ∈ [w859662 S.w579066 u, w023256 (w859662 S.w579066 u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [w907164]; simp
    obtain ⟨X, w966046, w872320, w334160⟩ := key _ hb' b rfl d
    rw [hmax, hmax, w774199, w872320, w817746 b,
      w349689 _ _ (mul_nonneg (w934694 _ _) w966046) w544922,
      w349689 _ _ (mul_nonneg (w934694 _ _) (N.nonneg _)) w544922, w334160]

end w818691

theorem w818691 : w731940 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN w512847
  exact ⟨w439130.w165290.w818691.w349842 K F D u hu S L Θ hN w512847,
    w439130.w165290.w818691.w350246 K F D u hu S L Θ hN w512847⟩

end w439130.w165290
