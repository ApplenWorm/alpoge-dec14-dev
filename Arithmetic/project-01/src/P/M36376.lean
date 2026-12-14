import P.M41977
import P.M40084
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132
open w901613 MvPolynomial Module IntermediateField Filter w955610 E291425 ENNReal
noncomputable section
variable {ν : ℕ}

theorem v578396 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {A Λ d D B P c w e J X Q : Γ} {m k a r r' p q j s t ν : ℕ}
    (w579066 : w ≠ 0) (w858269 : B ≠ 0) (h0 : A ≤ w ^ (2 * r') * Λ)
    (h1 : Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) ≤ P)
    (h2 : D ^ (ν + 1) * B ^ (2 * (ν + 1) * a * r) = c * w ^ (k * r)) (hp : 34 * k * r = p + 2 * r' * m)
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r')
    (h3 : 1 ≤ w ^ (j * j) * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))) (h4 : B * X ^ s = Q)
    (ht : (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t) : (d * c ^ 34) ^ (j * j) * A ^ (m * (j * j)) ≤
      J ^ ((j + 2 * ν) * (j + ν) * p) * (P ^ (j * j) * Q ^ (q * (j * j)) * e ^ (2 * ν * j * p) * X ^ t) := by
  have a1 : d * c ^ 34 * A ^ m * w ^ p ≤ P * B ^ q := by
    calc _ ≤ d * c ^ 34 * (w ^ (2 * r') * Λ) ^ m * w ^ p := by gcongr
      _ = Λ ^ m * d * (c * w ^ (k * r)) ^ 34 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show k * r * 34 = p + 2 * r' * m by rw [← hp]; ring, pow_add]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) * B ^ q := by
        rw [← h2, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * (ν + 1) * a * r * 34 = a * r' * (ν + 1 + (ν + 1)) + q by linarith, pow_add,
          show (ν + 1) * 34 = 17 * (ν + 1 + (ν + 1)) by ring]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  generalize (j + 2 * ν) * (j + ν) = n at h3 ht ⊢
  generalize j * j = i at h3 ht ⊢
  calc _ ≤ (d * c ^ 34) ^ i * A ^ (m * i) * (w ^ i * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ n) ^ p :=
        le_mul_of_one_le_right' (one_le_pow_of_one_le' h3 p)
    _ = (d * c ^ 34 * A ^ m * w ^ p) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by
        simp only [mul_pow, ← pow_mul, mul_comm p i]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (P * B ^ q) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by gcongr
    _ = _ := by rw [ht, ← h4]; simp only [mul_pow, ← pow_mul, pow_add, mul_assoc s]; simp only [mul_comm, mul_left_comm, mul_assoc]
theorem w246762 {ν a r r' : ℕ} (h : r' ≤ r) : 2 * (ν + 1) * a * r' ≤ 68 * (ν + 1) * a * r :=
  Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) h
theorem w299172 {n b r r' : ℕ} (h : r' ≤ r) : 2 * r' * (4 * n) ≤ 34 * (8 * n + b) * r := by
  have := Nat.mul_le_mul_left (8 * n) h
  nlinarith [Nat.zero_le (b * r), Nat.zero_le (n * r)]
theorem w469220 {ν p q s n a b r r' : ℕ} (hp : 34 * (8 * n + b) * r = p + 2 * r' * (4 * n))
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') (w173738 : 4 * n = a * s) : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r := by
  zify at hp hq w173738 ⊢
  linear_combination -(ν + 1 : ℤ) * hp + s * hq + (68 * (ν + 1) * r - 2 * (ν + 1) * r' : ℤ) * w173738
theorem w894574 {ν p q s b r j t : ℕ} (h : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r)
    (ht : t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p) :
    (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t := by
  zify at h ht ⊢
  linear_combination (j * j : ℤ) * h - ht
theorem w753280 {ν j p c' Y a r' : ℕ} (hY : Y = (ν + 1) * (3 * ν + 2 * ν * ν)) (hj : j = p * (2 * ν * c' + Y) + 1) (ha : 0 < a)
    (hr : 0 < r') : 2 * ν * j * p * c' + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p + 1 ≤ a * r' * (j * j) := by
  have w271445 : 0 < j := by omega
  have w085608 : j * j = j * (p * (2 * ν * c' + Y) + 1) := by rw [← hj]
  have w219224 : (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ Y * j := by
    calc (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ (ν + 1) * (3 * ν * j + 2 * ν * ν * j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ w271445) _)
      _ = Y * j := by rw [hY]; ring
  exact le_trans (by linarith [Nat.mul_le_mul_right p w219224]) (Nat.le_mul_of_pos_left (j * j) (Nat.mul_pos ha hr))
theorem w060896 {ν a b q r r' C : ℕ} (hC : C = 100 * (ν + 1) * 2 ^ ν) (w085426 : 4 * b ≤ a) (hr : r ≤ 2 ^ ν * r')
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') :
    (ν + 1 + (ν + 1)) * (r' * (2 * a + b)) + q + 34 * (ν + 1) * b * r + a * r' ≤ C * (a * r') := by
  have e1 := Nat.mul_le_mul_left ((ν + 1) * a) hr
  have e2 := Nat.mul_le_mul_left ((ν + 1) * b) hr
  have w694113 := Nat.mul_le_mul_right ((ν + 1) * 2 ^ ν * r') w085426
  have w033666 := Nat.mul_le_mul_right ((ν + 1) * r') w085426
  have w574061 := Nat.mul_le_mul_left ((ν + 1) * a * r') (Nat.one_le_two_pow (n := ν))
  have w727708 : a * r' ≤ (ν + 1) * a * r' := by nlinarith [Nat.zero_le (a * r')]
  rw [hC]
  linarith [Nat.zero_le ((ν + 1) * a * r' * 2 ^ ν), Nat.zero_le ((ν + 1) * a * r'), Nat.zero_le ((ν + 1) * b * r'),
    Nat.zero_le ((ν + 1) * b * 2 ^ ν * r')]
theorem w752609 (hV : w262917) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) : ∃ s₀, ∀ s ≥ s₀, IsEmpty (v999155 ν s η) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 100 * (ν + 1) * 2 ^ ν := ⟨_, rfl⟩
  refine ⟨⌈(C : ℝ) / η⌉₊ + 1, fun s hs => ⟨fun d => ?_⟩⟩
  have := charZero_of_injective_algebraMap (algebraMap w687479 d.σ.Q).injective
  have w127790 : (C : ℝ≥0∞) ≤ s * ENNReal.ofReal η := by
    rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul s.cast_nonneg]
    exact ofReal_le_ofReal ((div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_of_succ_le hs))))
  have s0 : 0 < s := by omega
  obtain ⟨b₀, A, e, c, hA, hc, he, hg⟩ := d.null s0
  obtain ⟨c', hc'⟩ := ENNReal.exists_nat_gt hc
  obtain ⟨b, hb⟩ : ∃ b, b = (ν + 1) * b₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (b + 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b + 2) * s := ⟨_, rfl⟩
  have w791763 : b + 2 ≤ n := hn ▸ Nat.le_mul_of_pos_right _ s0
  have w173738 : 4 * n = a * s := by rw [ha, hn]; ring
  obtain ⟨g, g1⟩ := w372156 d.Φ d.hom A hA (2 * a) (8 * n + b) (by rw [← hb]; linarith)
  obtain ⟨g', g2⟩ := w372156 d.Φ d.hom A hA a (4 * n + b) (by rw [← hb]; linarith)
  rw [← hb] at g1 g2
  obtain ⟨c₁, c0, hc₁⟩ := w800767 g
  let S := Finset.univ.biUnion fun a => (d.Φ a).coeffs
  have hS : ∀ x ∈ S, d.tow870640.w231743 x := fun x hx => by
    obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 h
    exact d.coef a α
  have hκ : ∀ a α, (d.Φ a).coeff α ∈ Subfield.closure (S : Set d.σ.Q) := fun a α => (eq_or_ne ((d.Φ a).coeff α) 0).elim
      (fun e => by rw [e]; exact zero_mem _) fun h =>
    Subfield.subset_closure (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, coeff_mem_coeffs _ h⟩)
  obtain ⟨c₀, hc₀, w857491⟩ := d.tow870640.v440608 (ν := ν) hV S hS _ rfl
  obtain ⟨w870404, w673175⟩ := ENNReal.exists_nat_gt hc₀
  obtain ⟨z, E, w617143, w020316, w209388⟩ := d.v208223 _ (d.w769326 S.countable_toSet hS).1 (d.w769326 S.countable_toSet hS).2
  obtain ⟨N₀, ⟨ε⟩⟩ := Finite.exists_equiv_fin (w611616 ν (4 * n + b))
  have d0 := fun t => w391470 ε g' E (fun i => z i t) (fun i a α => w617143 i (w955202 hκ (g2 _) α)) (fun i j h => w020316 i j h t)
    fun i => ((w209388 i).1 t).2
  obtain ⟨τ, _, w141433, a1, a2, a3⟩ := w907002 d.σ (fun i => w683382 (z (ε i))) (fun i e => (ofReal_pos.2 hη).not_ge
    ((w209388 (ε i)).2.trans_eq ((congrArg _ e).trans (d.σ.w130340 0)))) Finset.univ
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card (w611616 ν (8 * n + b)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = Fintype.card (w611616 ν (4 * n + b)) := ⟨_, rfl⟩
  rw [← hr] at hc₁
  have w080042 : r' ≤ r ∧ r ≤ 2 ^ ν * r' ∧ 0 < r' := ⟨by rw [hr, hr']; exact w331108 (by omega), by rw [hr, hr']; exact w853829 n b,
    by rw [hr']; exact Fintype.card_pos_iff.2 ⟨⟨0, by simp⟩⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, 34 * (8 * n + b) * r = p + 2 * r' * (4 * n) := Nat.exists_eq_add_of_le' (w299172 w080042.1)
  obtain ⟨q, hq⟩ : ∃ q, 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r' :=
    Nat.exists_eq_add_of_le' (w246762 w080042.1)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (ν + 1) * (3 * ν + 2 * ν * ν) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = p * (2 * ν * c' + Y) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p := ⟨_, rfl⟩
  have ind := v999155.v255836 _ (fun i => z i (.inl 0)) E (fun i => ⟨w617143 i, ((w209388 i).1 (.inl 0)).1.1⟩) (fun i j h => w020316 i j h (.inl 0))
    fun i => ((w209388 i).1 (.inl 0)).2
  choose D U p1 p2 w042049 using fun i => v779970 _ d.Φ d.hom hκ A hA (z i (.inl 0)) ((w209388 i).1 (.inl 0)).1.1
    ((ind (i + 1)).comp (Prod.mk (Fin.last i)) (Prod.mk_right_injective _)) ((4 * n + 2 * a) * (j + ν) + 8 * n + b) j
      (by omega) (by nlinarith)
  have hb' : ∀ i t, w231710 d.σ (fun O => w874281 O (z i t)) 1 ∧ w231710 d.σ (fun O => w874281 O fun c => eval (z i t) (d.Φ c)) 1 := fun i t =>
    have h := ((w209388 i).1 t).1
    have h0 : z i t ≠ 0 := fun e => one_ne_zero (h.1.symm.trans (congrFun e 0))
    ⟨⟨_, inferInstance, _, h0, fun _ => rfl, h.2.2.1⟩, _, inferInstance, _, fun e => h0 (d.w458269 _ (congrFun e)), fun _ => rfl,
      h.2.2.2⟩
  have key := w857491 ((j + 2 * ν) * (j + ν) * p * w870404 + 1) (fun i a => z i (.inl 0) a.succ) (fun i a => ((w209388 i).1 (.inl 0)).1.2.1 _)
    (ind _) (fun i => D i) (fun i => U i) (fun i => p1 i) (fun i => p2 i) τ w141433 (fun _ => _) (4 * n * (j * j))
    ((j + 2 * ν) * (j + ν) * p) _ _ a1
    (fun i => ⟨pow_ne_zero (j * j) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => d0 t) (pow_ne_zero 34 c0)),
      ((((w231710.v227210 fun t => w231710.v227210 fun i => (((hb' (ε i) t).2.pow (2 * a)).mul ((hb' (ε i) t).1.pow b))).pow (j * j)).mul
        ((hb' i (.inl 0)).2.pow (q * (j * j)))).mul (he.pow (2 * ν * j * p))).mul ((hb' i (.inl 0)).1.pow t)⟩) fun O hO i => by
      have w494166 : ∀ q : ℚ, (q : d.σ.Q) ∈ O := fun q => map_ratCast (algebraMap w687479 d.σ.Q) q ▸ hO q
      obtain ⟨u, hu, u1, ξ, β, w396367, w087246, w105579⟩ := w042049 i O (e O) w494166 (hg O).1 (hg O).2.1 (hg O).2.2
      refine ⟨u, hu, u1, ?_⟩
      have s2 := Finset.prod_le_prod' fun t (_ : t ∈ Finset.univ) => w651658 O g hν w494166 w396367 g1 w791763 le_rfl (fun α => g' α)
        (fun α => ⟨g2 α, (g' α).2⟩) fun i => z (ε i) t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← hr'] at s2
      rw [map_pow, map_mul, map_pow, map_prod]
      refine v578396 ((map_ne_zero _).2 w396367.ne) ((map_ne_zero _).2 w396367.w936143) ?_ s2 ?_ hp hq w105579 w087246 ?_
      · rw [a2, Finset.prod_comm, pow_mul, hr', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod' fun i _ => w669564 O _ w396367.ne _
      · rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hc₁ ξ w396367.ne,
          show w637976 g (2 * a) ξ β = _ from Matrix.det_mul_column _ _, Finset.prod_const, Finset.card_univ, ← hr, mul_pow,
          mul_right_comm, ← pow_mul, ← pow_mul, show 2 * a * (r * (ν + 1)) = 2 * (ν + 1) * a * r by ring, ← mul_pow,
          inv_mul_cancel₀ w396367.w936143, one_pow, one_mul]
        rfl
      · exact w894574 (w469220 hp hq w173738) ht
  have lo : ((C * (a * r' * (j * j)) : ℕ) : ℝ≥0∞) ≤ (4 * n * (j * j) : ℕ) * d.σ.w868153 w141433 := by
    rw [show 4 * n * (j * j) = a * s * (j * j) by rw [w173738], a3]
    refine le_trans ?_ (mul_le_mul_right (Finset.card_nsmul_le_sum _ _ _ fun i _ => (w209388 (ε i)).2) _)
    rw [Nat.cast_mul, Finset.card_univ, ← hr', nsmul_eq_mul]
    exact (mul_le_mul_left w127790 _).trans_eq (by push_cast; ring)
  replace key := ((mul_le_mul_right lo _).trans key).trans (add_le_add (mul_le_mul_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hc'.le _)) le_rfl) _) (mul_le_mul_right w673175.le _))
  rw [← hr', Fintype.card_sum, Fintype.card_fin] at key
  norm_cast at key
  have w085426 : 4 * b ≤ a := by omega
  have f1 := w753280 (c' := c') (a := a) hY hj (by omega) w080042.2.2
  have f2 := w060896 hC w085426 w080042.2.1 hq
  have fin : ∀ N A B : ℕ, (N + 1) * A ≤ (N + 1) * B + N → A ≤ B := fun N A B h => by_contra fun l => by
    linarith [Nat.mul_le_mul_left (N + 1) (show B + 1 ≤ A by omega)]
  have w475049 := fin _ _ _ key
  have w303567 := Nat.mul_le_mul_right (j * j) f2
  clear * - w475049 w303567 f1 ht
  linarith
theorem w831092 (hV : w262917) (N : ℕ) (hN : 1 ≤ N) : w985791.w710439 N := w721604 (ν := N) (w752609 hV hN)
theorem w310185 : w985791.w995760 := fun hV N hN => w831092 hV N hN

end
end w985791.w524132
