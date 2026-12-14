import P.M03287

noncomputable section

namespace w439130.w893729.w122520

open Module w902588 IntermediateField NumberField w848704 Val v999155
open w839332 (split w050328)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v950772 (V : ValuationSubring K) {c x a : K} (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - 25 * x ^ 6 - x ^ 2 + 25)
    (h0 : V.valuation 244109376 = 1) (h1 : (1 / x) ^ 2 * (c * a) ∈ V)
    (h2 : ((8 * x ^ 7 - 150 * x ^ 5 - 2 * x) / a) ^ 2 * (c * a) ∈ V) : c ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * c ∈ V) : c ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : c * (8 * x ^ 6 - 150 * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    have h4 : (-41672 * x ^ 6 + 260350 * x ^ 4 + 9763750 * x ^ 2) ∈ V ∧
        5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813 ∈ V := by
      constructor <;> apply_rules [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    refine aux h0 ?_
    convert add_mem (mul_mem h4.1 h1) (mul_mem h4.2 h3) using 1
    rw [e]
    field_simp
    ring
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : 25 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 25 * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem, ofNat_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (25 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 25 * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem v187407 (X : Frame k K) :
    X.D (X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) = 8 * X.x ^ 7 - 150 * X.x ^ 5 - 2 * X.x := by
  have h5 : X.D 25 = 0 := X.D.map_natCast 25
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, h5, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem v489398 [w030724 k K] (cl : w325526) (w287158 : w984841.w387482) (X : Frame k K) {y : K} (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) : (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  have := w030724.w734117 (k := k) K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (w943420 cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := w287158 k K X Q
  have hD := v187407 X
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.v494659 0 x
  · have hx := (cl.w130204 k K Q x).mpr h
    have h1 : Q.v494659 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
      rw [cl.w130204, Q.w428718 (pow_ne_zero 2 hy), Q.v182947 cl.w633397 hy] at this
      exact .inr (by omega)
    have h2 : 244109376 - (x ^ 7 - 25 * x ^ 5 - x) * (-41672 * x ^ 5 + 260350 * x ^ 3 + 9763750 * x) ∈ Q.R ∧
        (x ^ 7 - 25 * x ^ 5 - x) * (5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813) * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    rw [cl.w130204, cl.w130204] at h2
    have h3 := Q.w058150 cl.w633397 (Q.w133803 cl.w041664 6102734400⁻¹) (Q.w305260 cl.w633397 cl.w252861
      (Q.w058150 cl.w633397 h2.1 (Q.w826404 (neg_nonpos.mpr (d1 h)) h1)) (Q.w058150 cl.w633397 h2.2 (w404452 cl X h1)))
    convert w981926 cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀, map_ofNat]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    field_simp
    linear_combination (exp := 1)
      (-244109376 + (x ^ 7 - 25 * x ^ 5 - x) * (-41672 * x ^ 5 + 260350 * x ^ 3 + 9763750 * x)) * e +
      (x ^ 7 - 25 * x ^ 5 - x) * (5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813) * hD
  · have t := v753664.v798554 cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.w428718 x0] at h
    have w383179 := v753664.const cl (y := Q) 25
    have h1 := (((((w383179.mul cl (t.pow cl 8)).v121055 cl (t.pow cl 6)).v121055 cl (w383179.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).v308409 cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.w058150 cl.w633397 (w981926 cl (.inr (Q.w926864 cl.w633397 x0).ge : Q.v494659 (-Q.v121985 x) x⁻¹) 8) h1
    refine Q.w826404 (m := (8 : ℕ) * -Q.v121985 x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_ofNat, map_one]
    congr 1
    field_simp
    ring

theorem w121659 (cl : w325526) (w287158 : w984841.w387482) (va : Val.v602443) (pl : v010040.w110534) {F K : Type} [Field F]
    [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] {n g : ℕ} (P : w209440 F K n)
    (X : Frame w687479 K) {y : K} (l : FinitePlace F) (top : adjoin w687479 {X.x, y} = ⊤) (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) (rat : P.v542217 F X.x) (hl : l 25 < 1) : ¬w163250 P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.w427449]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.w427449, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.w762185 w687479 _ nat
  generalize E.fin l = v at *
  have w573381 (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast w573381 n ▸ nat n
  replace hl : β 25 < 1 := by exact_mod_cast w573381 25 ▸ hl
  have unit : β 244109376 = 1 := by
    rw [show (244109376 : w687479) = 1 + 25 * 9764375 by norm_num]
    exact β.map_one_add_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_right' (nat 9764375)).trans_lt hl)
  have w780697 : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← unit, show (244109376 : w687479) = 2 * 122054688 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 122054688))
  have x0 : X.x ≠ 0 := by simpa using w255467 X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).mp ((h1 2 le_rfl).1.ge (v489398 cl w287158 X hy e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, w573381] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, w844658, w486047⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at w486047
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at w486047
    have h4 : V.valuation 244109376 = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((w844658 244109376⁻¹).mpr (by simp [w573381, unit]))
      rw [map_inv₀, map_ofNat, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (ofNat_mem V _)) (h5.resolve_left ?_)
      rw [← map_ofNat (algebraMap w687479 K)]
      simp
    have := (hi j).trans ((w844658 _).mp (v950772 V x0 y2 e h4 (X.hD ▸ w486047 X.x (by simp))
      (by rw [← v187407 X, ← e]; exact w486047 _ (by simp))))
    exact_mod_cast w573381 _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (25 : w687479) (n := m + 2) m.succ.succ_pos
  have w623347 : 0 < β 25 := (Valuation.pos_iff β).mpr (by norm_num)
  have w126696 (m) : β (r m) ^ (m + 2) = β 25 := by rw [← map_pow, hr]
  have w575353 (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, w623347.ne] using w126696 m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (w126696 m ▸ hl)
  have := (cl.w438562 w687479 K X.x (w255467 X)).1
  choose μ hμ using fun m => (va.w739387 w687479 K β X.x 0).1 (β (r m)) (w575353 m)
    (fun h => (minpoly.mem_range_of_degree_eq_one w687479 _ (IsAlgClosed.degree_eq_one_of_irreducible w687479
      (minpoly.irreducible h.isIntegral))).elim fun c hc => w255467 X c hc.symm) inferInstance
  have w871141 (m c) : μ m (algebraMap w687479 K c) = β c := by
    have := hμ m (.C c)
    rw [Polynomial.aeval_C, (va.poly w687479 β 0 (β (r m)) (w575353 m)).const] at this
    exact_mod_cast this
  have w743280 (m) : μ m 25 = β (r m) ^ (m + 2) := by rw [w126696, ← w871141 m, map_ofNat (algebraMap w687479 K)]
  have w382937 (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly w687479 β 0 (β (r m)) (w575353 m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / 25 ∈ {φ ∈ (μ m').valuationSubring | P.v542217 F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq, and_iff_left (show P.v542217 F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_ofNat]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, w382937, w743280, div_le_one₀ (pow_pos (w575353 _) _),
      pow_le_pow_iff_right_of_lt_one₀ (w575353 _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.v542217 F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, w871141, w573381]
    exact NNReal.coe_le_coe.symm
  have w220987 : y ^ 2 ∈ w687479⟮X.x⟯ := by
    have := mem_adjoin_simple_self w687479 X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top w220987 u
    refine w050328 (X.x • X.D) (μ m) _ (by rw [← w780697, ← w871141 m, map_ofNat (algebraMap w687479 K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) w220987)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, w382937]
    exact_mod_cast w747473.w750255 va.poly X β 0 (ρ := β (r m)) (w575353 m) _ (hμ m) a ha
  have w911673 : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, w871141, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, w382937, e] at w911673
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine w911673.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, w382937, w743280, ← pow_add] <;> exact h7 _ (by omega)

end w439130.w893729.w122520
