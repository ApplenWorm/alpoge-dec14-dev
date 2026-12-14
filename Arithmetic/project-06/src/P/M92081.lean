module

public import P.M52119

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace w461327.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem w179310 (hx : x ≠ 0) (hz : z ≠ 0) : w698702 w (x * z) = w698702 w x + w698702 w z := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem w617896 (x : L) (n : ℕ) : w698702 w (x ^ n) = n * w698702 w x := by
  simp [w698702, WithZero.log_pow]

theorem w893979 (x : L) : w698702 w x⁻¹ = -w698702 w x := by simp [w698702]

theorem w190106 : 0 ≤ w698702 w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, w698702]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, w698702]; simp

theorem w608412 (e1 : 1 ≤ w784294 w) (μ : ℕ) : w698702 w (μ.factorial : L) ≤ μ * w784294 w := by
  have := w.isPrime
  have w702372 : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [w784294, h, w698702] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right w702372⟩
  obtain ⟨v, t, w408590, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact w408590
  rw [e, Nat.cast_mul, Nat.cast_pow, w179310 (pow_ne_zero _ (by exact_mod_cast w702372)) (by
    rintro h; simp [h] at t1), w617896, w698702.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem w134935 (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (w698702 w s : ℝ) ≤ max 0 (-(w698702 w j : ℝ)) := by
  by_cases h : 0 ≤ w698702 w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using w190106.1 h, by simp [w698702]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, w698702])
    exact ⟨j⁻¹, inv_ne_zero this, w190106.1 (by rw [w893979]; omega), by simp [this], by simp [w893979]⟩

def w822783 (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ v588094 b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem w592511 (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem w822783.add (h : w822783 a s) (h' : w822783 b t) : w822783 (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [v588094, add_mul]
    rw [finsum_add_distrib (w592511 h.1) (w592511 h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem w798351 (c : ℝ) : v588094 (fun w => c * a w) = c * v588094 a := by
  simp only [v588094, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem w822783.mul (h : w822783 a s) {c : ℝ} (c0 : 0 ≤ c) : w822783 (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (w798351 c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem w822783.le (h : w822783 b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : v588094 a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (w592511 (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (w592511 h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (w841836 w).le) (Nat.cast_nonneg _)).trans h.2

theorem w725980 (h0 : ∀ w, 0 ≤ a w) : 0 ≤ v588094 a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (w841836 w).le) (Nat.cast_nonneg _)

theorem w894484 (x : L) (h : ∀ w, w698702 w x = 0 → a w = 0) : a.support.Finite :=
  (w752128 x).subset fun w e z => e (h w z)

theorem w128078 (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    w822783 (fun w => max 0 (-(w698702 w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := w637834 j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(w698702 w j : ℝ))) (w841836 w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, w894484 j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem w358110 (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, w097175, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (w097175.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def w653033 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem w550599 (E : Ext) (W : w952240) (ι : L →+* ℂ) {ξ : ℂ} (w988070 : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, w822783 o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, w653033 ι w O → ι c * ξ ∈ O) → 0 ≤ w698702 w c + o w := by
  obtain ⟨d, x, d0, H⟩ := w358110 E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, w823203⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := w823203 0 z
    exact (map_ne_zero σ).2 w988070 z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * w698702 w x, ⟨w894484 x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [w798351, v588094, w461980 x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, w823203⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := w823203 z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 w823203
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := w823203 u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← w190106, w179310 (pow_ne_zero _ c0) x0, w617896] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem w605095 (h : w653033 ι w O) {k : ℕ} {u v : ℂ} (c : w217070 ι w k u v) (w456038 : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem w746492 (P : w196953) (h : w949631 P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← w506107, w383786, ← P.w739387, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← w196953.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem w288504 (E : Ext) (W : w952240) (hL : w860681) (w820612 : Loc) : w950587 := by
  intro p hp i y U w903925 w223984 y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y w903925 w223984 y2
  have p0 := hp.out.pos
  choose μ w802905 w538570 w179563 using fun t => C.order U τ t c
  have d := w927525 C.toCore c τ
  have J := w331106 c2
  obtain ⟨ρ, w873201, w288486, e⟩ := w057365 p0 d (w802905 _) J
  obtain ⟨-, -, -, -, -, z⟩ := w320401 p d (w802905 P.τ)
  replace w179563 := w179563 P.τ
  generalize μ P.τ = ν at w288486 e z w179563
  have w988070 : (-p : ℂ) ^ ν * (ρ * w521249 P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero w873201 (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have w085608 : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have w598983 : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * w521249 P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 w560602
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at w560602
    have := ((w737616 C.toCore c ha a1 a2).w107538 p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 w560602
    rw [w800016 _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := w550599 E W ι w988070 (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (w598983 O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ w085608, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using w731718 C c w903925 J e w988070 z σ
  obtain ⟨t0, t1, t2⟩ := w128078 j
  obtain ⟨w579078, w368369, w740169⟩ := w128078 j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ w784294 w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → w822783 (fun w : HeightOneSpectrum (𝓞 L) =>
      if w698702 w (l : L) = 0 then 0 else w784294 w) (log l) := fun l h =>
    ⟨w894484 l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, w822783 (fun w => if w698702 w j < 0 ∧ w698702 w (6 * p : L) = 0 then w784294 w else 0) (w455305 p j) ∧
      0 ≤ w455305 p j := fun j => ⟨⟨w894484 j fun w h => by simp [h], le_rfl⟩,
        w725980 fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have w314287 : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((w740169.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, w624511⟩ := hs w
      by_cases g : w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w j ∧ 0 ≤ w698702 w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := w737616 (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact w190106.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := w820612 O p A (R U τ) w903925 (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (w190106.1 (show 0 ≤ w698702 w (6 * p : L)⁻¹ by rw [w893979]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (w746492 P (hj' ▸ (hO _).2 (w190106.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => w354877 c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, w456038, a, b, c⟩ := w624511 Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(w605095 hO a w456038 hx).1, (w605095 hO b w456038 hx).1, fun v v0 => (w605095 hO (c v v0) le_rfl hx).1⟩,
                  (w802905 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (w605095 hO a w456038 hx).2, (w605095 hO b w456038 hx).2⟩) w288486
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [w893979, w617896, w698702.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast w538570 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, w780697, w991243⟩ := w134935 w j
        obtain ⟨v, v0, v1, v2, v3⟩ := w134935 w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) w085608)) fun O hO =>
          w598983 O u v ((hO _).2 u1) ((hO _).2 w780697) ((hO _).2 v1) ((hO _).2 v2)
        rw [w179310 (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) w085608), w179310 (pow_ne_zero _ u0) w085608,
          w617896, w617896, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(w624511 Q h).1, (w624511 Q h).2.1, (w624511 Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (w698702 w (ν.factorial : L) : ℝ) ≤ ν * w784294 w := by exact_mod_cast w608412 ((W L).1 w).1 ν
        have f2 : w698702 w (6 * p : L) = w698702 w (2 : L) + w698702 w (3 : L) + w698702 w (p : L) := by
          rw [← w179310 two_ne_zero three_ne_zero, ← w179310 (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left w991243 (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have w702372 : (37 : ℝ) ≤ p := by exact_mod_cast w903925
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have w079641 := le_self_pow₀ l1 three_ne_zero
  have w166225 : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have w285968 : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have w087246 := (q j).2
  have w105579 := (q j').2
  have w095620 := ν.cast_nonneg (α := ℝ)
  rw [w798351, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + w455305 p j + w455305 p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le w087246, mul_nonneg D.le w105579]
  have w744651 : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) w095620))))
  refine le_of_mul_le_mul_left ?_ w314287
  linarith [mul_le_mul_of_nonneg_right w179563 w744651, mul_nonneg w314287.le w744651, mul_nonneg w095620 w744651]

end
end w461327.B
