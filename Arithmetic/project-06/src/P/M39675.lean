module
public import P.M14444
public import P.M38574

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem w131724 {M K : Type*} [Field K] [Fintype K] (S : Finset M)
    (A B C D : M → K) {α β γ δ s : K} (hδ : δ ≠ 0)
    (hinj : ∀ x y, A x = A y → B x = B y → C x = C y → D x = D y → x = y)
    (h : ∀ x ∈ S, A x * D x - B x * C x = s ∧ δ * D x = α * A x + β * B x + γ * C x) :
    S.card ≤ 2 * Fintype.card K ^ 2 := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x => δ * B x = γ * A x), two_mul]
  have hc : (Finset.univ : Finset (K × K)).card = Fintype.card K ^ 2 := by simp [sq]
  refine add_le_add ?_ ?_ <;> rw [← hc]
  · refine Finset.card_le_card_of_injOn (fun x => (A x, C x)) (fun _ _ => by simp) ?_
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hx hy hxy
    have hB : B x = B y := mul_left_cancel₀ hδ (by rw [hx.2, hy.2, hxy.1])
    exact hinj x y hxy.1 hB hxy.2
      (mul_left_cancel₀ hδ (by rw [(h x hx.1).2, (h y hy.1).2, hxy.1, hB, hxy.2]))
  · refine Finset.card_le_card_of_injOn (fun x => (A x, B x)) (fun _ _ => by simp) ?_
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hx hy hxy
    obtain ⟨hx1, hx2⟩ := h x hx.1
    obtain ⟨hy1, hy2⟩ := h y hy.1
    rw [← hxy.1, ← hxy.2] at hy1 hy2
    have hC : C x = C y := mul_left_cancel₀ (sub_ne_zero.2 hx.2)
      (by linear_combination -δ * hx1 + δ * hy1 + A x * hx2 - A x * hy2)
    exact hinj x y hxy.1 hxy.2 hC (mul_left_cancel₀ hδ (by rw [hx2, hy2, hC]))

private theorem w829531 {v : ℝ} (w573381 : 0 < v) (S : Finset ℕ) :
    ∑ d ∈ S, (d : ℝ) * exp (-(v * d)) ≤ (v ^ 2)⁻¹ := by
  set s := exp (-(v / 2)) with hs
  have hs0 : 0 < s := exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have w344415 : s ^ 2 < 1 := by nlinarith
  have w220495 : ∀ d : ℕ, exp (-(v * d)) = (s ^ 2) ^ d := fun d => by
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [w220495]
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one (r := s ^ 2)
    (by rwa [Real.norm_of_nonneg (sq_nonneg s)])
  refine (sum_le_hasSum S (fun d _ => by positivity) hsum).trans ?_
  have hE : exp (v / 2) * s = 1 := by rw [hs, ← Real.exp_add]; simp
  have w840198 := Real.self_le_sinh_iff.mpr (show 0 ≤ v / 2 by linarith)
  rw [Real.sinh_eq, ← hs] at w840198
  have w036682 : s * v ≤ 1 - s ^ 2 := by nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) w036682 2

theorem w394530 {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((w927908 k).card : ℝ) * exp (-(k : ℝ) / b) ≤ 2 * b ^ 2 := by
  set S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.Ioo 0 (M + 1)).sigma fun _ => (Finset.range (M + 1)).sigma fun d => Finset.range d
  set f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun y => exp (-(y.1 / b * y.2.1)) with hf
  set e : (Σ _ : ℕ, ℕ × ℕ × ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun x => ⟨x.2.1, x.2.2.2, x.2.2.1⟩
  have hmem : ∀ x ∈ (Finset.Icc 1 M).sigma w927908,
      x.2.1 * x.2.2.2 = x.1 ∧ e x ∈ S := by
    rintro ⟨k, a, b', d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, w927908, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨h1, h2⟩, ⟨h3, -, h4⟩, h5, w911673⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
    exact ⟨h5, by simp only [S, e, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_range]; omega⟩
  have hinj : Set.InjOn e ((Finset.Icc 1 M).sigma w927908) := by
    rintro ⟨k, a, b', d⟩ hx ⟨k', a', b'', d'⟩ hy hxy
    have h1 := (hmem _ hx).1
    have h2 := (hmem _ hy).1
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at hxy h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := hxy
    rw [← h1, ← h2]
  calc ∑ k ∈ Finset.Icc 1 M, ((w927908 k).card : ℝ) * exp (-(k : ℝ) / b)
      = ∑ x ∈ (Finset.Icc 1 M).sigma w927908, f (e x) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx => ?_
        have h1 : x.1 * x.2.2 = k := (hmem ⟨k, x⟩ (Finset.mem_sigma.2 ⟨hk, hx⟩)).1
        simp only [hf, e, ← h1]
        congr 1
        push_cast
        ring
    _ = ∑ y ∈ ((Finset.Icc 1 M).sigma w927908).image e, f y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ S, f y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 fun x hx => (hmem x hx).2) fun _ _ _ => (exp_pos _).le
    _ = ∑ a ∈ Finset.Ioo 0 (M + 1), ∑ d ∈ Finset.range (M + 1), (d : ℝ) * exp (-(a / b * d)) := by
        simp [S, hf, Finset.sum_sigma]
    _ ≤ ∑ a ∈ Finset.Ioo 0 (M + 1), b ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioo.1 ha).1
        refine (w829531 (div_pos ha0 hb) _).trans (le_of_eq ?_)
        field_simp
    _ ≤ 2 * b ^ 2 := by
        rw [← Finset.mul_sum, mul_comm]
        have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (M + 1)
        norm_num at h
        gcongr

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private theorem w937471 (t : ZMod p) {X : w892617 p} (hX : X ≠ 0) :
    (Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ w624301 X ψ = 0).card ≤ 2 * p ^ 2 := by
  have w855606 : ∀ x y : w892617 p, x 0 0 = y 0 0 → x 0 1 = y 0 1 → x 1 0 = y 1 0 → x 1 1 = y 1 1 →
      x = y := fun x y h1 h2 h3 h4 => by
    rw [Matrix.eta_fin_two x, Matrix.eta_fin_two y, h1, h2, h3, h4]
  set S := Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ w624301 X ψ = 0
  have hS : ∀ ψ ∈ S, ψ 0 0 * ψ 1 1 - ψ 0 1 * ψ 1 0 = t ∧
      X 0 0 * ψ 1 1 - X 0 1 * ψ 1 0 - X 1 0 * ψ 0 1 + X 1 1 * ψ 0 0 = 0 := by
    intro ψ hψ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hψ).2
    rw [Matrix.det_fin_two] at h1
    simp only [w624301, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    exact ⟨h1, by linear_combination h2⟩
  refine le_of_le_of_eq (b := 2 * Fintype.card (ZMod p) ^ 2) ?_ (by rw [ZMod.card])
  by_contra hlt
  refine hX (w855606 _ _ ?_ ?_ ?_ ?_) <;> by_contra w713276 <;> refine hlt ?_
  · exact w131724 S (· 0 0) (· 0 1) (· 1 0) (· 1 1) (α := -X 1 1) (β := X 1 0)
      (γ := X 0 1) (s := t) w713276 w855606 fun x hx => ⟨(hS x hx).1, by linear_combination (hS x hx).2⟩
  · exact w131724 S (· 0 1) (· 0 0) (· 1 1) (· 1 0) (α := -X 1 0) (β := X 1 1)
      (γ := X 0 0) (s := -t) w713276 (fun x y h1 h2 h3 h4 => w855606 x y h2 h1 h4 h3) fun x hx =>
        ⟨by linear_combination -(hS x hx).1, by linear_combination -(hS x hx).2⟩
  · exact w131724 S (· 1 0) (· 0 0) (· 1 1) (· 0 1) (α := -X 0 1) (β := X 1 1)
      (γ := X 0 0) (s := -t) w713276 (fun x y h1 h2 h3 h4 => w855606 x y h2 h4 h1 h3) fun x hx =>
        ⟨by linear_combination -(hS x hx).1, by linear_combination -(hS x hx).2⟩
  · exact w131724 S (· 1 1) (· 0 1) (· 1 0) (· 0 0) (α := -X 0 0) (β := X 1 0)
      (γ := X 0 1) (s := t) w713276 (fun x y h1 h2 h3 h4 => w855606 x y h4 h2 h3 h1) fun x hx =>
        ⟨by linear_combination (hS x hx).1, by linear_combination (hS x hx).2⟩

private theorem w900913 (ht : t ≠ 0) {X : w892617 p} (hX : X ≠ 0) :
    (Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ ∃ k : ZMod p, X = k • ψ).card ≤ 2 := by
  set S := Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ ∃ k : ZMod p, X = k • ψ
  rcases S.eq_empty_or_nonempty with h | ⟨w652736, h₀⟩
  · simp [h]
  refine (Finset.card_le_card (t := {w652736, -w652736}) fun ψ hψ => ?_).trans Finset.card_le_two
  obtain ⟨h1, k, hk⟩ := (Finset.mem_filter.1 hψ).2
  obtain ⟨h2, k₀, hk₀⟩ := (Finset.mem_filter.1 h₀).2
  have w532320 : k₀ ≠ 0 := by
    rintro rfl
    exact hX (by rw [hk₀, zero_smul])
  have w557112 := congrArg Matrix.det (hk.symm.trans hk₀)
  rw [Matrix.det_smul, Matrix.det_smul, h1, h2, Fintype.card_fin] at w557112
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ ht w557112) with rfl | rfl
  · exact Or.inl (smul_right_injective _ w532320 (hk.symm.trans hk₀))
  · refine Or.inr (smul_right_injective _ w532320 ?_)
    simp only [smul_neg]
    rw [← hk₀, hk, _root_.neg_smul, neg_neg]

private theorem w846588 (hp : 37 ≤ p) (ht : t ≠ 0) {k : ℕ} (hk : 0 < k)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det = k) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t),
        w531529 ψ (X.map ((↑) : ℤ → ZMod p)) k ≤
      3 * 10 ^ 7 * (p ^ 2 * exp (-(k : ℝ) / √p) + exp (-(k : ℝ) / (2 * (p * √p)))) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : (6 : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by linarith)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w354342 : exp (-(k : ℝ) / (p * √p)) ≤ exp (-(k : ℝ) / (2 * (p * √p))) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left w532320 (by positivity) (by nlinarith)
  by_cases h0 : X.map ((↑) : ℤ → ZMod p) = 0
  · have hdvd : ∀ i j, (p : ℤ) ∣ X i j := fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (congrFun h0 i) j)
    have hpk : (p : ℤ) * p ∣ k := by
      rw [← hX, Matrix.det_fin_two]
      exact (mul_dvd_mul (hdvd 0 0) (hdvd 1 1)).sub (mul_dvd_mul (hdvd 0 1) (hdvd 1 0))
    have w760410 : (p : ℝ) * p ≤ k := by exact_mod_cast Int.le_of_dvd (by exact_mod_cast hk) hpk
    have hw : ∀ ψ : w892617 p, w531529 ψ (X.map ((↑) : ℤ → ZMod p)) k ≤
        2 * (exp (-(√p / 2)) * exp (-(k : ℝ) / (2 * (p * √p)))) := fun ψ => by
      have h1 : exp (-(k : ℝ) / (p * √p)) ≤ exp (-(√p / 2)) * exp (-(k : ℝ) / (2 * (p * √p))) := by
        rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (by positivity), add_mul,
          show -(k : ℝ) / (2 * (p * √p)) * (p * √p) = -k / 2 by field_simp]
        nlinarith
      have h2 : exp (-(k : ℝ) / √p) ≤ exp (-(k : ℝ) / (p * √p)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left w532320 (by positivity) (by nlinarith)
      unfold w531529
      split_ifs <;> nlinarith [exp_pos (-(k : ℝ) / √p), exp_pos (-(k : ℝ) / (p * √p))]
    have hcard : ((Finset.univ.filter fun ψ : w892617 p => ψ.det = t).card : ℝ) ≤
        15 * 10 ^ 6 * exp (√p / 2) := by
      have h1 : (Finset.univ.filter fun ψ : w892617 p => ψ.det = t).card ≤ p ^ 4 :=
        (Finset.card_le_univ _).trans_eq (by simp [Matrix, ← pow_mul])
      have h2 := Real.pow_div_factorial_le_exp (√p / 2) (by positivity) 8
      have h3 : (√(p : ℝ) / 2) ^ 8 = p ^ 4 / 256 := by
        rw [div_pow, show √(p : ℝ) ^ 8 = (√(p : ℝ) ^ 2) ^ 4 by ring, hss]
        norm_num
      have h4 : ((Finset.univ.filter fun ψ : w892617 p => ψ.det = t).card : ℝ) ≤ p ^ 4 := by
        exact_mod_cast h1
      rw [h3] at h2
      norm_num [Nat.factorial] at h2
      linarith [exp_pos (√(p : ℝ) / 2)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun ψ _ => hw ψ).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ 15 * 10 ^ 6 * exp (√p / 2) *
          (2 * (exp (-(√p / 2)) * exp (-(k : ℝ) / (2 * (p * √p))))) := by gcongr
      _ = 3 * 10 ^ 7 * exp (-(k : ℝ) / (2 * (p * √p))) := by
        rw [Real.exp_neg]
        field_simp
        norm_num
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
  · have h1 : ((Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧
        w624301 (X.map ((↑) : ℤ → ZMod p)) ψ = 0).card : ℝ) ≤ 2 * p ^ 2 := by
      exact_mod_cast w937471 t h0
    have h2 : ((Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧
        ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ).card : ℝ) ≤ 2 := by
      exact_mod_cast w900913 ht h0
    simp only [w531529, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_add, ← mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (h1.trans (by nlinarith [sq_nonneg (p : ℝ)])) (exp_pos _).le)
      (mul_le_mul (h2.trans (by norm_num)) w354342 (exp_pos _).le (by positivity))

theorem w778826.w248103 (H : w778826 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {k : ℕ} (hk : k ∈ Finset.Icc 1 m₀) {Y : Matrix (Fin 2) (Fin 2) ℤ}
    (hY : Y.det = k) : ((24 * w121813 c t Y).toNat : ℝ) ≤
      3 * 10 ^ 10 * N₀ * (p ^ 2 * exp (-(k : ℝ) / √p) + exp (-(k : ℝ) / (2 * (p * √p)))) := by
  obtain ⟨w578897, w053627⟩ := Finset.mem_Icc.1 hk
  have hX : Y.adjugate.det = k := by rw [Matrix.det_adjugate, hY]; simp
  have hX' : (k : ZMod p) = (Y.adjugate.map ((↑) : ℤ → ZMod p)).det := by
    have h := RingHom.map_det (Int.castRingHom (ZMod p)) Y.adjugate
    rw [hX] at h
    simpa using h
  have w220495 : ∀ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t),
      (w335448 c ψ Y.adjugate : ℝ) ≤
        40 * N₀ * w531529 ψ (Y.adjugate.map ((↑) : ℤ → ZMod p)) k := by
    intro ψ hψ
    obtain ⟨-, -, -, -, -, -, w700477, -⟩ := H.2.2 ψ (Finset.mem_filter.1 hψ).2
    unfold w335448
    split_ifs
    · unfold w531529
      push_cast
      split_ifs <;> positivity
    · rw [hX]
      exact (w700477 k _ w578897 w053627 hX').2
  have hsum := Finset.sum_le_sum w220495
  rw [← Finset.mul_sum, ← Int.cast_sum] at hsum
  have h2 := mul_le_mul_of_nonneg_left (w846588 hp ht w578897 hX)
    (show (0 : ℝ) ≤ 40 * N₀ by positivity)
  rcases le_total (24 * w121813 c t Y) 0 with h | h
  · rw [Int.toNat_eq_zero.2 h, Nat.cast_zero]
    positivity
  · have h3 : ((24 * w121813 c t Y).toNat : ℝ) = 24 * (w121813 c t Y : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    have h4 : (0 : ℝ) ≤ N₀ * (p ^ 2 * exp (-(k : ℝ) / √p) + exp (-(k : ℝ) / (2 * (p * √p)))) := by
      positivity
    rw [h3, w121813]
    linarith

theorem w342043 :
    (p : ℝ) ^ 3 ≤ 2 * Fintype.card SL(2, ZMod p) := by
  let f : (ZMod p)ˣ × ZMod p × ZMod p → SL(2, ZMod p) := fun x =>
    ⟨!![x.1, x.2.1; x.2.2, (x.1⁻¹ : (ZMod p)ˣ) * (1 + x.2.1 * x.2.2)], by
      rw [Matrix.det_fin_two_of, ← mul_assoc, Units.mul_inv]
      ring⟩
  have hf : Function.Injective f := fun x y h => by
    have e := fun i j => congrFun (congrFun (congrArg Subtype.val h) i) j
    exact Prod.ext (Units.ext (e 0 0)) (Prod.ext (e 0 1) (e 1 0))
  have h := Fintype.card_le_of_injective f hf
  have hp := (Fact.out : p.Prime).two_le
  simp only [Fintype.card_prod, ZMod.card_units, ZMod.card] at h
  have h' : ((p - 1 : ℕ) : ℝ) * (p * p) ≤ Fintype.card SL(2, ZMod p) := by exact_mod_cast h
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
  nlinarith [mul_nonneg (sub_nonneg.2 hp') (mul_self_nonneg (p : ℝ))]

theorem w519647 (ht : t ≠ 0) (hψ : ψ.det = t) :
    Set.BijOn (fun g : SL(2, ZMod p) => (g⁻¹).1 * ψ) (Finset.univ : Finset SL(2, ZMod p))
      (Finset.univ.filter fun φ : w892617 p => φ.det = t) := by
  have hu : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  refine ⟨fun g _ => ?_, fun g _ g' _ h => ?_, fun φ hφ => ?_⟩
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [Matrix.det_mul, (g⁻¹).2, one_mul, hψ]
  · exact inv_injective (Subtype.ext (((Matrix.isUnit_iff_isUnit_det ψ).2 hu).mul_right_cancel h))
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ
    have w557112 : (φ * ψ⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, hφ, hψ, Ring.inverse_eq_inv, mul_inv_cancel₀ ht]
    refine ⟨(⟨φ * ψ⁻¹, w557112⟩ : SL(2, ZMod p))⁻¹, by simp, ?_⟩
    exact (congrArg (fun g : SL(2, ZMod p) => g.1 * ψ) (inv_inv _)).trans
      (Matrix.nonsing_inv_mul_cancel_right ψ φ hu)

end w387988
