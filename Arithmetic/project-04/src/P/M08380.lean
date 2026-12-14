import P.M32806
import P.M40362
import P.M86264

set_option autoImplicit false
noncomputable section
namespace w803620.w852492
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem w914628 {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem w385291 (f : v021549 k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := w897264.w163539 f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem w829455 (n : U ≠ ⊥) (g : w194778 k (U' : Set K)) : w194778 k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, w845128, b, w841755, e⟩ => ⟨_, Submodule.mul_mem_mul m w845128, _, Submodule.mul_mem_mul m w841755, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem w752021 (n : U ≠ ⊥) (g : w194778 k (U : Set K)) {j : ℕ} (h : 0 < j) : w194778 k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact w829455 (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem w516983 {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : v762676 τ u c ∈ w380327 τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem w751369 {S : Set K} {u : K} (h : u ∈ S) : C u ∈ w380327 τ S := by
  simpa [v762676] using w516983 (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem w370546 {s s' : MvPowerSeries σ K} (h : s ∈ w380327 τ (U : Set K)) (h' : s' ∈ w380327 τ (U' : Set K)) : s * s' ∈ w380327 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : v762676 τ u c * v762676 τ u' c' = v762676 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [v762676, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact w516983 (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem w637111 {s : MvPowerSeries σ K} (h : s ∈ w380327 τ (U : Set K)) (i : ℕ) : s ^ i ∈ w380327 τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact w751369 (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact w370546 ih h
theorem w431664 [LinearOrder σ] {T j : ℕ} (h : w993584 τ U T) (w271445 : 0 < j) : ∀ γ ∈ w047340 τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j w271445 s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem w095269 (j : ℕ) : v857391 F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [v857391, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def w488808 (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (w972652 : w771207) (w938558 : w920300) (w266859 : w823793) (cn : w171515) [CharZero k] (f : v021549 k K) (w281695 : v775441 k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : w169058 t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : w194778 k (U : Set K)) (a0 : 0 < a) (is : w163397 τ U a) (cp : w993584 τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * w488808 n₀) * N := by
  have := w684624 k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := w266859 k F K f w281695 _ t D τ U ty fg a is
  have w229978 : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have w051240 : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((w972652 F K _ n₀ w051240 hd).2 w229978).and_eventually ((cn k F K f w281695 _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (w752021 ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (w488808 n₀)))).exists
  have w271445 : 0 < j := (Nat.zero_le _).trans_lt h₃
  have w236842 := w431664 cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at w236842
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset w236842)).trans (Nat.mul_le_mul_left _ ((w095269 _).le.trans h₁))
  have w575353 : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (w051240.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j w229978 (Submodule.finrank_eq_zero.1 z)
  rw [w095269, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ w575353)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have w160042 : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := w914628 (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := w488808 n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos w160042 w271445])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ w160042)) (by unfold w488808; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (w938558 k F K f w281695 _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N w236842 h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * w488808 n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem w791373 : w803620.w204995 := by
  intro w676138 w786356 w972652 w938558 ord w938749 w266859 cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * w488808 n₀)), fun k K _ _ _ _ f w281695 n hn w627172 U B b i fU w953869 w523663 w889255 w277002 i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := w385291 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans w627172)
  obtain ⟨D, hD, -⟩ := (w676138 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (w786356.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, w041592⟩ := (ord k K w281695 _ t D τ U ty fU).1 b hb
  obtain ⟨β, w142726, w564077⟩ := B.exists_mem_ne_zero_of_ne_bot w523663
  have w535036 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have w899990 : U ^ i * B ≠ ⊥ := mul_ne_zero w535036 w523663
  have w249025 := (fU.pow i).mul w953869
  obtain ⟨j, w271445, a, ha, cp, hs⟩ := (ord k K w281695 _ t D τ _ ty w249025).2.2 (b * i) (Nat.mul_pos w277002 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, w370546 (w637111 ms i) (w751369 w142726),
    mul_ne_zero (pow_ne_zero i s0) fun z => w564077 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right w041592 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos w277002 i0) w271445).trans_le ha)
  obtain ⟨F, w824006, w983202, hF⟩ := w938749 k K w281695 _ t D τ _ ty (w249025.pow j) a a0 hs
  have w461042 : v021549 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.w283778.w642101 le_top f))
  obtain ⟨q, t', ht', e'⟩ := w385291 w461042
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact w824006 (bot_unique fun x m => w281695 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (w676138 k F w461042 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (w786356.1 k F w461042 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans w627172).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, w279451, l⟩ := low w972652 w938558 w266859 cn f w281695 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (w249025.pow j) (pow_ne_zero j w899990)
    (w752021 w899990 (w829455 w535036 w889255) w271445) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, w824006, w983202, j * j', Nat.mul_pos w271445 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * w488808 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end w803620.w852492
