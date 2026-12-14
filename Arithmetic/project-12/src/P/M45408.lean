import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module


namespace w710159

def w360382 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a ρ : PadicAlgCl p) (w : Valuation F Γ) : Prop :=
  (∀ g, w875373 (w g) = 0) ∧ (∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) ∧
  (∀ P : (PadicAlgCl p)[X], w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) =
    P.support.sup fun n => w (algebraMap _ F (P.coeff n))) ∧ w η < 1

def w240037 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a : PadicAlgCl p) (u : Valuation F Γ) : Prop :=
  w877358 (PadicAlgCl p) u ∧ w875373 (u (z - algebraMap _ F a)) = 1 ∧
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ u (η - algebraMap _ F t) < 1

theorem w234287 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, w668408 c 0 ρ := by
  by_cases h0 : c = 0
  · obtain ⟨ρ, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.mp h1, h2, ?_⟩
    rw [h0, norm_zero]
    exact lt_max_of_lt_right h1
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have h1 : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have w401770 : ρ ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hρ]; norm_num)
    have w083854 : 0 < ‖ρ‖ := norm_pos_iff.mpr w401770
    refine ⟨ρ, Or.inr rfl, w401770, ?_, ?_⟩
    · nlinarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      nlinarith

namespace w998107

def w670339 (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

theorem w346741 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    w670339 p x = ‖x‖ :=
  rfl

theorem w283266 (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (w670339 p) :=
  PadicAlgCl.isNonarchimedean p

theorem w509780 {p : ℕ} [Fact p.Prime] :
    ∃ v : AbsoluteValue (PadicAlgCl p)[X] ℝ, IsNonarchimedean v ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ v P) ∧ ∃ n, v P = ‖P.coeff n‖ := by
  have hna := w283266 p
  have hI := gaussNorm_isAbsoluteValue (v := w670339 p) (c := 1) hna one_pos
  refine ⟨IsAbsoluteValue.toAbsoluteValue (gaussNorm (w670339 p) 1), ?_, ?_⟩
  · exact isNonarchimedean_gaussNorm (w670339 p) hna zero_le_one
  · intro P
    refine ⟨fun n => ?_, ?_⟩
    · have h := P.le_gaussNorm (w670339 p) zero_le_one n
      simpa [w346741] using h
    · obtain ⟨n, hn⟩ := P.exists_eq_gaussNorm (w670339 p) 1
      exact ⟨n, by simpa [w346741] using hn⟩

theorem w903549 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) {P Q : K[X]}
    (hQ : Q ≠ 0) :
    v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).num /
      v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).denom = v P / v Q := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q with hf
  have hd := RatFunc.denom_ne_zero f
  have hQ' : algebraMap K[X] (RatFunc K) Q ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hd' : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have h1 : algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := RatFunc.num_div_denom f
  rw [div_eq_div_iff hd' hQ', ← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective K h1
  have h3 : v f.num * v Q = v P * v f.denom := by rw [← map_mul, ← map_mul, h2]
  rw [div_eq_div_iff (v.pos hd).ne' (v.pos hQ).ne']
  exact h3


theorem w259750 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) (w573381 : IsNonarchimedean v) :
    ∃ v' : AbsoluteValue (RatFunc K) ℝ, IsNonarchimedean v' ∧
      ∀ P : K[X], v' (algebraMap K[X] (RatFunc K) P) = v P := by
  let g : RatFunc K → ℝ := fun f => v f.num / v f.denom
  have hg : ∀ P Q : K[X], Q ≠ 0 →
      g (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = v P / v Q :=
    fun P Q hQ => w903549 v hQ
  have hrep : ∀ x : RatFunc K, ∃ a b : K[X], b ≠ 0 ∧
      x = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    fun x => ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  have w713276 : ∀ b : K[X], b ≠ 0 → algebraMap K[X] (RatFunc K) b ≠ 0 := fun b hb => by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hnn : ∀ x, 0 ≤ g x := fun x => div_nonneg (v.nonneg _) (v.nonneg _)
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_mul_div_comm, ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), hg _ _ (mul_ne_zero hb hd), hg _ _ hb,
      hg _ _ hd, map_mul v, map_mul v, div_mul_div_comm]
  have w579418 : ∀ x, g x = 0 ↔ x = 0 := by
    intro x
    have hd := v.pos (RatFunc.denom_ne_zero x)
    change v x.num / v x.denom = 0 ↔ x = 0
    rw [div_eq_zero_iff, or_iff_left hd.ne', AbsoluteValue.eq_zero, RatFunc.num_eq_zero_iff]
  have hna : ∀ x y, g (x + y) ≤ g x ⊔ g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_add_div _ _ (w713276 b hb) (w713276 d hd), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_add, hg _ _ (mul_ne_zero hb hd), hg _ _ hb, hg _ _ hd, map_mul v]
    have hb' := v.pos hb
    have hd' := v.pos hd
    rw [div_le_iff₀ (mul_pos hb' hd')]
    refine (w573381 _ _).trans (max_le ?_ ?_)
    · calc v (a * d) = v a / v b * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_left (mul_pos hb' hd').le
    · calc v (b * c) = v c / v d * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_right (mul_pos hb' hd').le
  refine ⟨{ toFun := g
            map_mul' := hmul
            nonneg' := hnn
            eq_zero' := w579418
            add_le' := fun x y => (hna x y).trans
              (max_le (le_add_of_nonneg_right (hnn y)) (le_add_of_nonneg_left (hnn x))) },
    fun x y => hna x y, fun P => ?_⟩
  change v (algebraMap K[X] (RatFunc K) P).num / v (algebraMap K[X] (RatFunc K) P).denom = v P
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one v, div_one]

theorem w766085 {E : Type} [Field E] (v : AbsoluteValue E ℝ) (w573381 : IsNonarchimedean v) :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (f : E →+* L),
      (∀ x, ‖f x‖ = v x) ∧ ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine ⟨UniformSpace.Completion (WithAbs v), inferInstance, inferInstance,
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom, ?_, ?_⟩
  · intro x
    change ‖((WithAbs.toAbs v x : WithAbs v) : UniformSpace.Completion (WithAbs v))‖ = v x
    rw [UniformSpace.Completion.norm_coe]
    rfl
  · intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact w573381 a.ofAbs b.ofAbs

theorem w486486 {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [Algebra (PadicAlgCl p) L]
    {T : L} (hT : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖)
    {a ρ : PadicAlgCl p} (hρ : ρ ≠ 0) :
    Transcendental (PadicAlgCl p) (algebraMap _ L a + algebraMap _ L ρ * T) ∧
      ‖algebraMap _ L a + algebraMap _ L ρ * T‖ = max ‖a‖ ‖ρ‖ := by
  set Q : (PadicAlgCl p)[X] := C a + C ρ * X with hQ
  have w869645 : aeval T Q = algebraMap _ L a + algebraMap _ L ρ * T := by
    simp [hQ]
  have hc : ∀ n, Q.coeff n = if n = 0 then a else if n = 1 then ρ else 0 := by
    intro n
    rcases n with _ | _ | n <;> simp [hQ, coeff_C, coeff_X]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP0, hP⟩
    have hcomp : aeval T (P.comp Q) = 0 := by
      rw [aeval_comp, w869645]
      exact hP
    have w713276 : P.comp Q ≠ 0 := by
      rw [Ne, comp_eq_zero_iff]
      rintro (h | ⟨_, h⟩)
      · exact hP0 h
      · have h1 := congrArg (fun R => R.coeff 1) h
        simp only [coeff_C, hc] at h1
        exact hρ (by simpa using h1)
    apply w713276
    ext n
    have h := (hT (P.comp Q)).1 n
    rw [hcomp, norm_zero] at h
    simpa using norm_le_zero_iff.mp h
  · rw [← w869645]
    obtain ⟨hle, n, hn⟩ := hT Q
    apply le_antisymm
    · rw [hn, hc n]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp
    · refine max_le ?_ ?_
      · simpa [hc] using hle 0
      · simpa [hc] using hle 1

theorem w105746 {L : Type} [NormedField L] (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → L) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem w014677 {L : Type} [NormedField L]
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {μ : ℝ} {ξ ζ : L} (hξ : ‖ξ‖ ≤ μ) (hζ : ‖ζ‖ ≤ μ)
    (n : ℕ) : ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ ‖ξ - ζ‖ * μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hμ : 0 ≤ μ := (norm_nonneg _).trans hξ
    have he : ξ ^ (n + 1 + 1) - ζ ^ (n + 1 + 1) =
        ξ * (ξ ^ (n + 1) - ζ ^ (n + 1)) + (ξ - ζ) * ζ ^ (n + 1) := by ring
    rw [he]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖ξ‖ * ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ μ * (‖ξ - ζ‖ * μ ^ n) :=
            mul_le_mul hξ ih (norm_nonneg _) hμ
        _ = ‖ξ - ζ‖ * μ ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (norm_nonneg _)

theorem w973126 {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [CompleteSpace L]
    [Algebra (PadicAlgCl p) L] (hL : ∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (w579418 : ‖Φ.coeff 0‖ < 1)
    (w313712 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {x y : L} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ ξ : L, ξ = MvPolynomial.aeval ![x, y, ξ] Φ ∧ ‖ξ‖ < 1 := by
  set μ : ℝ := max ‖Φ.coeff 0‖ (max ‖x‖ ‖y‖) with w795119
  set lam : ℝ := max μ ‖Φ.coeff (Finsupp.single 2 1)‖ with w821520
  have hμ1 : μ < 1 := max_lt w579418 (max_lt hx hy)
  have w585435 : lam < 1 := max_lt hμ1 w313712
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (le_max_left _ _)
  have w450180 : ‖x‖ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have w346099 : ‖y‖ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have w215843 : ‖Φ.coeff 0‖ ≤ μ := le_max_left _ _
  have w333300 : μ ≤ lam := le_max_left _ _
  have w342044 : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ lam := le_max_right _ _
  have w740422 : 0 ≤ lam := hμ0.trans w333300
  let f : L → L := fun ξ => MvPolynomial.aeval ![x, y, ξ] Φ
  have hf : ∀ ξ, f ξ = ∑ d ∈ Φ.support, algebraMap (PadicAlgCl p) L (Φ.coeff d) *
      (x ^ d 0 * y ^ d 1 * ξ ^ d 2) := by
    intro ξ
    simp [f, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_three]
  have hmaps : ∀ ξ : L, ‖ξ‖ ≤ μ → ‖f ξ‖ ≤ μ := by
    intro ξ hξ
    rw [hf]
    refine w105746 hu _ _ hμ0 fun d _ => ?_
    rw [norm_mul, hL, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    by_cases hd : d = 0
    · subst hd
      simpa using w215843
    · have hs : d 0 + d 1 + d 2 ≠ 0 := by
        intro h
        apply hd
        ext i
        fin_cases i <;> simp <;> omega
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ‖ ^ d 2)
          ≤ 1 * (μ ^ d 0 * μ ^ d 1 * μ ^ d 2) := by
            gcongr
            exact hint d
        _ = μ ^ (d 0 + d 1 + d 2) := by ring
        _ ≤ μ := pow_le_of_le_one hμ0 hμ1.le hs
  have hlip : ∀ ξ ζ : L, ‖ξ‖ ≤ μ → ‖ζ‖ ≤ μ → ‖f ξ - f ζ‖ ≤ lam * ‖ξ - ζ‖ := by
    intro ξ ζ hξ hζ
    rw [hf, hf, ← Finset.sum_sub_distrib]
    refine w105746 hu _ _ (mul_nonneg w740422 (norm_nonneg _)) fun d _ => ?_
    rw [← mul_sub, norm_mul, hL, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow]
    cases hk : d 2 with
    | zero =>
      rw [pow_zero, pow_zero, sub_self, norm_zero, mul_zero, mul_zero]
      exact mul_nonneg w740422 (norm_nonneg _)
    | succ k =>
      have hp := w014677 hu hξ hζ k
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ ^ (k + 1) - ζ ^ (k + 1)‖)
          ≤ ‖Φ.coeff d‖ * (μ ^ d 0 * μ ^ d 1 * (‖ξ - ζ‖ * μ ^ k)) := by gcongr
        _ = (‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k)) * ‖ξ - ζ‖ := by ring
        _ ≤ lam * ‖ξ - ζ‖ := by
          gcongr
          by_cases he : d 0 + d 1 + k = 0
          · have hd : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp <;> omega
            rw [he, pow_zero, mul_one, hd]
            exact w342044
          · calc ‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k) ≤ 1 * μ :=
                mul_le_mul (hint d) (pow_le_of_le_one hμ0 hμ1.le he) (by positivity) zero_le_one
              _ ≤ lam := by rw [one_mul]; exact w333300
  let B : Set L := Metric.closedBall (0 : L) μ
  have hB : ∀ ξ : L, ξ ∈ B ↔ ‖ξ‖ ≤ μ := fun ξ => mem_closedBall_zero_iff
  have : CompleteSpace B :=
    completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, (hB 0).2 (by simpa using hμ0)⟩⟩
  let g : B → B := fun ξ => ⟨f ξ, (hB _).2 (hmaps ξ ((hB _).1 ξ.2))⟩
  have hK : ContractingWith (⟨lam, w740422⟩ : NNReal) g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · exact NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; exact w585435)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip a b ((hB _).1 a.2) ((hB _).1 b.2)
  let w988070 : B := ContractingWith.fixedPoint g hK
  have hfix : g w988070 = w988070 := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨(w988070 : L), ?_, lt_of_le_of_lt ((hB _).1 w988070.2) hμ1⟩
  exact (congrArg Subtype.val hfix).symm

theorem w335302 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Φ : MvPolynomial (Fin 3) K) (a b : F) :
    (MvPolynomial.aeval ![C a, C b, X] Φ : F[X]).coeff 1 =
      ∑ m ∈ Φ.support.filter (fun m => m 2 = 1),
        algebraMap K F (Φ.coeff m) * a ^ m 0 * b ^ m 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, ← C_pow, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : m 2 = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem w778431 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0 := by
  intro h
  have hz : z ≠ 0 := fun h0 => hE.free (h0 ▸ isAlgebraic_zero)
  have h1 := congrArg (fun P : F[X] => P.coeff 1) h
  simp only [coeff_sub, coeff_X_one, coeff_zero, w335302] at h1
  set S := Φ.support.filter (fun m => m 2 = 1) with w677583
  set N := S.sum (fun m => m 1) with w902749
  have hle : ∀ m ∈ S, m 1 ≤ N := fun m hm =>
    Finset.single_le_sum (f := fun m : Fin 3 →₀ ℕ => m 1) (fun _ _ => Nat.zero_le _) hm
  set Q : (PadicAlgCl p)[X] :=
    X ^ N - ∑ m ∈ S, C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) with w880091
  have hQ : aeval z Q = 0 := by
    have e : ∑ m ∈ S, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
        (algebraMap (PadicAlgCl p) F c / z) ^ m 1 = 1 := by linear_combination -h1
    have w220495 : ∀ m ∈ S, aeval z (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) =
        z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
          (algebraMap (PadicAlgCl p) F c / z) ^ m 1) := by
      intro m hm
      have w830813 : z ^ N = z ^ m 1 * z ^ (N - m 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle m hm)]
      rw [w830813, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, pow_add, div_pow]
      field_simp
    rw [w880091, map_sub, map_pow, aeval_X, map_sum, Finset.sum_congr rfl w220495, ← Finset.mul_sum,
      e, mul_one, sub_self]
  have w307765 : Q = 0 := by
    by_contra w713276
    exact hE.free ⟨Q, w713276, hQ⟩
  have hN := congrArg (fun P : (PadicAlgCl p)[X] => P.coeff N) w307765
  simp only [w880091, coeff_sub, coeff_X_pow_self, finsetSum_coeff, coeff_C_mul_X_pow,
    coeff_zero] at hN
  have hlt : ‖∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨m, hm, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hS
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    refine lt_of_le_of_lt hle' ?_
    split_ifs with hc
    · have w304552 : m 2 = 1 := (Finset.mem_filter.mp hm).2
      have w254759 : m 0 = m 1 := by have := hle m hm; omega
      rcases Nat.eq_zero_or_pos (m 1) with h0 | hpos
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp [h0, w254759, w304552]
        rw [h0, pow_zero, mul_one, hm1]
        exact hE.one
      · rw [norm_mul, norm_pow]
        calc ‖Φ.coeff m‖ * ‖c‖ ^ m 1 ≤ 1 * ‖c‖ ^ m 1 :=
              mul_le_mul_of_nonneg_right (hE.int m) (by positivity)
          _ < 1 := by
            rw [one_mul]
            exact pow_lt_one₀ (norm_nonneg _) hE.thin hpos.ne'
    · simp
  have hs : ∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0) = 1 := by
    linear_combination -hN
  rw [hs, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem w754076 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) {L : Type} [Field L] [Algebra (PadicAlgCl p) L]
    {Z : L} (w512847 : Transcendental (PadicAlgCl p) Z) :
    ∃ ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L, ψ (AdjoinSimple.gen (PadicAlgCl p) z) = Z := by
  refine ⟨(IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental Z w512847).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental z hz).symm.toAlgHom), ?_⟩
  have h1 : (RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen (PadicAlgCl p) z) =
      RatFunc.X := by
    have := RatFunc.algEquivOfTranscendental_symm_aeval z hz (X : (PadicAlgCl p)[X])
    rw [aeval_X] at this
    rw [this, RatFunc.algebraMap_X]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1]
  exact RatFunc.algEquivOfTranscendental_X Z w512847

theorem w383354 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (σ : A →ₐ[R] B) (Φ : MvPolynomial (Fin 3) R) (x y : A) :
    (X - MvPolynomial.aeval ![C x, C y, X] Φ : A[X]).map (σ : A →+* B) =
      X - MvPolynomial.aeval ![C (σ x), C (σ y), X] Φ := by
  rw [Polynomial.map_sub, map_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C x, C y, X] (Polynomial.mapAlgHom σ))
  simp only [AlgHom.comp_apply, coe_mapAlgHom] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem w463995 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Φ : MvPolynomial (Fin 3) R) (a b ξ : B) :
    (X - MvPolynomial.aeval ![C a, C b, X] Φ : B[X]).eval ξ =
      ξ - MvPolynomial.aeval ![a, b, ξ] Φ := by
  rw [eval_sub, eval_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C a, C b, X] ((Polynomial.aeval ξ).restrictScalars R))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem w198023 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ)
    (hf : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0)
    {L : Type} [Field L] [Algebra (PadicAlgCl p) L] (ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L)
    {ξ : L} (hξ : ξ = MvPolynomial.aeval ![ψ (AdjoinSimple.gen (PadicAlgCl p) z),
      algebraMap _ L c / ψ (AdjoinSimple.gen (PadicAlgCl p) z), ξ] Φ) :
    ∃ φ : F →ₐ[PadicAlgCl p] L, φ z = ψ (AdjoinSimple.gen (PadicAlgCl p) z) ∧ φ η = ξ := by
  classical
  let w007432 : Algebra (PadicAlgCl p)⟮z⟯ L := ψ.toRingHom.toAlgebra
  have : IsScalarTower (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ L :=
    IsScalarTower.of_algebraMap_eq fun k => (ψ.commutes k).symm
  set g := AdjoinSimple.gen (PadicAlgCl p) z with hg
  set w864189 : ((PadicAlgCl p)⟮z⟯)[X] :=
    X - MvPolynomial.aeval ![C g, C (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g), X] Φ
    with hfE
  have w101753 : algebraMap (PadicAlgCl p)⟮z⟯ F g = z := AdjoinSimple.algebraMap_gen _ z
  have hF : w864189.map (algebraMap (PadicAlgCl p)⟮z⟯ F) =
      (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) := by
    have h := w383354 (IsScalarTower.toAlgHom (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ F) Φ g
      (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [IsScalarTower.coe_toAlgHom] at h
    rw [hfE, h]
    simp only [IsScalarTower.toAlgHom_apply, map_div₀, w101753,
      ← IsScalarTower.algebraMap_apply]
  have hL : w864189.map (algebraMap (PadicAlgCl p)⟮z⟯ L) =
      (X - MvPolynomial.aeval ![C (ψ g), C (algebraMap _ L c / ψ g), X] Φ : L[X]) := by
    have h := w383354 ψ Φ g (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [map_div₀ ψ, AlgHom.commutes] at h
    exact h
  have w432456 : aeval η w864189 = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hF, w463995, ← hE.root, sub_self]
  have w713276 : w864189 ≠ 0 := fun h => hf (by rw [← hF, h, Polynomial.map_zero])
  have w795580 : w864189.natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← natDegree_map_eq_of_injective (algebraMap (PadicAlgCl p)⟮z⟯ F).injective, hF]
    exact hE.least
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← w795580]
    apply Nat.pos_of_ne_zero
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0] at w432456 w713276
    rw [aeval_C, map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ F).injective] at w432456
    exact w713276 (by rw [w432456, map_zero])
  have : FiniteDimensional (PadicAlgCl p)⟮z⟯ F := FiniteDimensional.of_finrank_pos hpos
  have hint : IsIntegral (PadicAlgCl p)⟮z⟯ η := IsIntegral.of_finite _ η
  have htop : ((PadicAlgCl p)⟮z⟯)⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hE.gen
  have w159613 : (minpoly (PadicAlgCl p)⟮z⟯ η).natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  obtain ⟨q, hq⟩ := minpoly.dvd (PadicAlgCl p)⟮z⟯ η w432456
  have w190203 : q ≠ 0 := by
    rintro rfl
    exact w713276 (by rw [hq, mul_zero])
  have w577688 : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) w190203, w795580, w159613] at h
    omega
  have w519300 : ξ ∈ (minpoly (PadicAlgCl p)⟮z⟯ η).aroots L := by
    rw [mem_aroots']
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    have h1 : aeval ξ w864189 = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hL, w463995, ← hξ, sub_self]
    rw [hq, eq_C_of_natDegree_eq_zero w577688, map_mul, aeval_C, mul_eq_zero] at h1
    refine h1.resolve_right ?_
    rw [map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ L).injective]
    intro h
    exact w190203 (by rw [eq_C_of_natDegree_eq_zero w577688, h, C_0])
  let e := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let w425015 : ((PadicAlgCl p)⟮z⟯)⟮η⟯ →ₐ[(PadicAlgCl p)⟮z⟯] L :=
    (algHomAdjoinIntegralEquiv (PadicAlgCl p)⟮z⟯ hint).symm ⟨ξ, w519300⟩
  let w163392 : F →ₐ[(PadicAlgCl p)⟮z⟯] L := w425015.comp e.symm.toAlgHom
  have hgen : e.symm η = AdjoinSimple.gen (PadicAlgCl p)⟮z⟯ η := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨w163392.restrictScalars (PadicAlgCl p), ?_, ?_⟩
  · have h := w163392.commutes g
    rw [w101753] at h
    rw [AlgHom.restrictScalars_apply, h]
    rfl
  · rw [AlgHom.restrictScalars_apply]
    show w425015 (e.symm η) = ξ
    rw [hgen]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen _ hint _

def w957950 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w300683 (r : ℝ) : w957950 r ≠ 0 := WithZero.coe_ne_zero

theorem w478341 (r s : ℝ) : w957950 r ≤ w957950 s ↔ r ≤ s := by
  unfold w957950
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem w122456 (r s : ℝ) :
    w957950 (r + s) = w957950 r * w957950 s := by
  unfold w957950
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem w808965 (r : ℝ) :
    w553964 (w957950 r) = r ∧ w875373 (w957950 r) = 0 := by
  unfold w957950 w553964 w875373
  simp

def w889787 {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g : F) : Γ :=
  if g = 0 then 0 else w957950 (Real.log ‖φ g‖)

theorem w492033 {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g h : F) :
    w889787 φ g ≤ w889787 φ h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  unfold w889787
  by_cases hg : g = 0
  · subst hg
    simp
  by_cases hh : h = 0
  · subst hh
    have : 0 < ‖φ g‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hg)
    simp only [hg, ite_false, ite_true, map_zero, norm_zero]
    constructor
    · intro h1
      exact absurd (le_zero_iff.mp h1) (w300683 _)
    · intro h1
      linarith
  · simp only [hg, hh, ite_false]
    rw [w478341]
    exact Real.log_le_log_iff (norm_pos_iff.mpr ((map_ne_zero φ).mpr hg))
      (norm_pos_iff.mpr ((map_ne_zero φ).mpr hh))

theorem w164710 {F L : Type} [Field F] [NormedField L] (φ : F →+* L)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ w : Valuation F Γ, (∀ g, w875373 (w g) = 0) ∧ (∀ g, w553964 (w g) = Real.log ‖φ g‖) ∧
      ∀ g h, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  refine ⟨{ toFun := w889787 φ
            map_zero' := by simp [w889787]
            map_one' := by
              simp only [w889787, one_ne_zero, ite_false, map_one, norm_one, Real.log_one]
              rfl
            map_mul' := ?_
            map_add_le_max' := ?_ }, ?_, ?_, ?_⟩
  · intro g h
    simp only [w889787]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg (mul_ne_zero hg hh), if_neg hg, if_neg hh, map_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hg))
        (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hh)), w122456]
  · intro g h
    show w889787 φ (g + h) ≤ max (w889787 φ g) (w889787 φ h)
    rw [le_max_iff, w492033, w492033]
    have := hu (φ g) (φ h)
    rw [← map_add] at this
    exact le_max_iff.mp this
  · intro g
    show w875373 (w889787 φ g) = 0
    unfold w889787
    split_ifs
    · simp [w875373]
    · exact (w808965 _).2
  · intro g
    show w553964 (w889787 φ g) = Real.log ‖φ g‖
    unfold w889787
    split_ifs with hg
    · simp [w553964, hg]
    · exact (w808965 _).1
  · exact w492033 φ

theorem w157974 (p : ℕ) [Fact p.Prime] :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (_ : Algebra (PadicAlgCl p) L) (T : L),
      (∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖) ∧
      (∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖ := by
  obtain ⟨v0, w961853, hP0⟩ := w509780 (p := p)
  obtain ⟨v, w573381, w940719⟩ := w259750 v0 w961853
  have hP : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ v (algebraMap _ (RatFunc (PadicAlgCl p)) P)) ∧
        ∃ n, v (algebraMap _ (RatFunc (PadicAlgCl p)) P) = ‖P.coeff n‖ := fun P => by
    rw [w940719]
    exact hP0 P
  obtain ⟨L, iN, iC, f, hf, hu⟩ := w766085 v w573381
  let _ : Algebra (PadicAlgCl p) L :=
    (f.comp (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))).toAlgebra
  have hC : ∀ t : PadicAlgCl p, algebraMap (PadicAlgCl p) L t =
      f (algebraMap _ (RatFunc (PadicAlgCl p)) (C t)) := by
    intro t
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rfl
  have key : ∀ P : (PadicAlgCl p)[X],
      aeval (f RatFunc.X) P = f (algebraMap _ (RatFunc (PadicAlgCl p)) P) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | monomial n t =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_X, hC]
  refine ⟨L, iN, iC, inferInstance, f RatFunc.X, ?_, hu, ?_⟩
  · intro t
    obtain ⟨h1, n, h2⟩ := hP (C t)
    rw [hC, hf]
    refine le_antisymm ?_ ?_
    · rw [h2, coeff_C]
      split_ifs <;> simp
    · simpa using h1 0
  · intro P
    rw [key, hf]
    exact hP P

end w998107

theorem w998107 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a ρ : PadicAlgCl p} (ha : w668408 c a ρ) :
    ∃ w : Valuation F Γ, w360382 z η a ρ w := by
  classical
  obtain ⟨L, _, _, _, T, hL, hu, hT⟩ := w998107.w157974 p
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨w592256, w512847⟩ := w998107.w486486 hT (a := a) hρ
  have hr : max ‖a‖ ‖ρ‖ < 1 := by
    refine max_lt ?_ ha.2.2.1
    rcases ha.1 with h | h
    · exact h.1
    · simp [h]
  have w247349 : 0 < ‖algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T‖ := by
    rw [w512847]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hρ) (le_max_right _ _)
  have hy : ‖algebraMap (PadicAlgCl p) L c /
      (algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T)‖ < 1 := by
    rw [norm_div, hL, div_lt_one w247349, w512847]
    exact ha.2.2.2
  obtain ⟨ξ, hξ, w512697⟩ := w998107.w973126 hL hu hE.int hE.zero hE.one (w512847 ▸ hr) hy
  obtain ⟨ψ, hψ⟩ := w998107.w754076 hE.free w592256
  obtain ⟨φ, w836293, w238108⟩ :=
    w998107.w198023 hE (w998107.w778431 hE) ψ (ξ := ξ) (by rw [hψ]; exact hξ)
  obtain ⟨w, hw0, w707429, w500811⟩ := w998107.w164710 φ.toRingHom hu
  have hnorm : ∀ t : PadicAlgCl p, ‖φ (algebraMap _ F t)‖ = ‖t‖ := fun t => by
    rw [AlgHom.commutes, hL]
  have w586594 : algebraMap (PadicAlgCl p) L ρ ≠ 0 := by
    rw [← norm_pos_iff, hL]
    exact norm_pos_iff.mpr hρ
  have w736347 : φ ((z - algebraMap _ F a) / algebraMap _ F ρ) = T := by
    rw [map_div₀, map_sub, AlgHom.commutes, AlgHom.commutes, w836293, hψ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ w586594]
  have hle : ∀ g h : F, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := w500811
  refine ⟨w, hw0, fun t => ?_, fun P => ?_, ?_⟩
  · rw [w707429]
    exact congrArg Real.log (hnorm t)
  · have w610328 : φ (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) = aeval T P := by
      rw [← w736347]
      exact (Polynomial.aeval_algHom_apply φ _ P).symm
    obtain ⟨h1, n, h2⟩ := hT P
    apply le_antisymm
    · have w143865 : w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) ≤
          w (algebraMap _ F (P.coeff n)) := by
        rw [hle, w610328, hnorm, h2]
      by_cases hn : n ∈ P.support
      · exact w143865.trans (Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) hn)
      · rw [Polynomial.mem_support_iff, not_not] at hn
        rw [hn, map_zero, map_zero] at w143865
        exact w143865.trans zero_le
    · exact Finset.sup_le fun m _ => by
        rw [hle, w610328, hnorm]
        exact h1 m
  · have h1 : ¬ w 1 ≤ w η := by
      rw [hle, map_one, w238108, norm_one]
      exact not_le.mpr w512697
    rw [map_one] at h1
    exact lt_of_not_ge h1

theorem w078674 {γ : Γ} (h : γ ≠ 0) (ho : w875373 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [w875373, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [w553964, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem w247147 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0) (h2 : w875373 δ = 0) :
    γ ≤ δ ↔ w553964 γ ≤ w553964 δ := by
  have e1 := w078674 hγ h1
  have e2 := w078674 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem w094548 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0) (h2 : w875373 δ = 0) :
    γ < δ ↔ w553964 γ < w553964 δ := by
  rw [← not_le, ← not_le, w247147 hδ hγ h2 h1]

theorem w187100 {γ ε : Γ} (h : γ < 1) (ho : w875373 γ = 0) (hε : ε ≠ 0) :
    ∃ N : ℕ, γ ^ N < ε := by
  by_cases h0 : γ = 0
  · exact ⟨1, by rw [h0, pow_one]; exact zero_lt_iff.mpr hε⟩
  have hr : w553964 γ < 0 := by
    have h1 : w875373 (1 : Γ) = 0 := by simp [w875373]; rfl
    have hl : w553964 (1 : Γ) = 0 := by simp [w553964]; rfl
    have := (w094548 h0 one_ne_zero ho h1).1 h
    rwa [hl] at this
  obtain ⟨e, rfl⟩ := WithZero.ne_zero_iff_exists.mp hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((ofLex (Multiplicative.toAdd e)).1 / w553964 γ)
  refine ⟨N, ?_⟩
  rw [w078674 h0 ho, ← WithZero.coe_pow, WithZero.coe_lt_coe, ← ofAdd_nsmul,
    ← ofAdd_toAdd e, Multiplicative.ofAdd_lt, Prod.Lex.lt_iff]
  left
  have := (div_lt_iff_of_neg hr).1 hN
  simpa [nsmul_eq_mul] using this

theorem w761354 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, w875373 (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) : v (algebraMap _ F s) ≤ v (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.1 (by simpa using h))
  rw [w247147 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem w746409 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, w875373 (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact (not_lt.2 (norm_nonneg s)) h
  by_cases hs : s = 0
  · simp only [hs, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht))
  rw [w094548 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_lt_log (norm_pos_iff.2 hs) h

theorem w875243 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v v' : Valuation F Γ} (h1 : ∀ g, w875373 (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, w553964 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (w860464 : ∀ g, w875373 (v' g) = 0)
    (h2' : ∀ t : PadicAlgCl p, w553964 (v' (algebraMap _ F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) : v (algebraMap _ F t) = v' (algebraMap _ F t) := by
  by_cases ht : t = 0
  · simp [ht]
  have a1 := (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  have a2 := (Valuation.ne_zero_iff v').2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  apply le_antisymm
  · rw [w247147 a1 a2 (h1 _) (w860464 _), h2, h2']
  · rw [w247147 a2 a1 (w860464 _) (h1 _), h2, h2']

theorem w543448 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {y : F} (hy : v y ≤ 1) (P : (PadicAlgCl p)[X]) :
    v (aeval y P) ≤ P.support.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [map_mul, map_pow]
  exact le_trans (mul_le_of_le_one_right' (pow_le_one' hy n))
    (Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n))) hn)

theorem w687970 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hw : w360382 z η a ρ w) :
    w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
  have := hw.2.2.1 X
  simpa using this

theorem w248405 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hw' : w360382 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ ≤ ‖σ‖) (hab : ‖a - b‖ ≤ ‖σ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) ≤ w' (aeval z P) := by
  have hσ' : algebraMap (PadicAlgCl p) F σ ≠ 0 := (_root_.map_ne_zero _).2 hσ
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hx := w687970 hw
  have hy : w ((z - algebraMap _ F b) / algebraMap _ F σ) ≤ 1 := by
    have e : z - algebraMap _ F b = algebraMap _ F ρ * ((z - algebraMap _ F a) /
        algebraMap _ F ρ) + algebraMap _ F (a - b) := by
      rw [map_sub]; field_simp; ring
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hσ')), e]
    apply Valuation.map_add_le
    · rw [map_mul, hx, mul_one]
      exact w761354 hw.1 hw.2.1 hr
    · exact w761354 hw.1 hw.2.1 hab
  have w337609 : aeval ((z - algebraMap _ F b) / algebraMap _ F σ) (P.comp (C b + C σ * X)) =
      aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_add, aeval_C, map_mul, aeval_X]
    field_simp
    rw [add_sub_cancel]
  rw [← w337609, hw'.2.2.1]
  exact le_trans (w543448 hy _) (le_of_eq (Finset.sup_congr rfl fun n _ =>
    w875243 hw.1 hw.2.1 hw'.1 hw'.2.1 _))

theorem w579085 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hw' : w360382 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = w' (aeval z P) :=
  le_antisymm (w248405 hw hw' hρ hσ hr.le (hab.trans hr.le) P)
    (w248405 hw' hw hσ hρ hr.ge (by rw [norm_sub_rev]; exact hab) P)

theorem w585225 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {v : Valuation F Γ}
    (w573381 : w360382 z η a ρ v) (ha : w668408 c a ρ) :
    v z < 1 ∧ v (algebraMap _ F c / z) < 1 := by
  obtain ⟨w660186, w401770, w653026, hc⟩ := ha
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 w401770
  have w337609 : z = algebraMap _ F a + algebraMap _ F ρ *
      ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    field_simp
    ring_nf
  have hG := w573381.2.2.1 (C a + C ρ * X)
  simp only [map_add, aeval_C, map_mul, aeval_X] at hG
  rw [← w337609] at hG
  have w940470 : v (algebraMap _ F ρ) ≤ v z := by
    rw [hG]
    exact Finset.le_sup_of_le (b := 1) (by simp [Polynomial.mem_support_iff, w401770]) (by simp)
  have hle_a : v (algebraMap _ F a) ≤ v z := by
    by_cases h0 : a = 0
    · simp [h0]
    rw [hG]
    exact Finset.le_sup_of_le (b := 0) (by simp [Polynomial.mem_support_iff, h0]) (by simp)
  have w350689 : ‖a‖ < 1 := by
    rcases w660186 with h | rfl
    · exact h.1
    · simp
  have hz : v z < 1 := by
    rw [w337609]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    rw [max_lt_iff, map_mul, w687970 w573381, mul_one]
    constructor
    · have := w746409 w573381.1 w573381.2.1 (s := a) (t := 1) (by simpa using w350689)
      simpa using this
    · have := w746409 w573381.1 w573381.2.1 (s := ρ) (t := 1) (by simpa using w653026)
      simpa using this
  refine ⟨hz, ?_⟩
  have hcz : v (algebraMap _ F c) < v z := by
    rcases lt_max_iff.1 hc with h | h
    · exact lt_of_lt_of_le (w746409 w573381.1 w573381.2.1 h) hle_a
    · exact lt_of_lt_of_le (w746409 w573381.1 w573381.2.1 h) w940470
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hcz)]
  exact hcz

theorem w974889 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s t y : F) :
    MvPolynomial.aeval ![s, t, y] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) := by
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp

theorem w165843 {x l : Γ} (hx : x ≤ l) (hl : l ≤ 1) (n : ℕ) : x ^ n ≤ 1 :=
  pow_le_one' (hx.trans hl) n

theorem w010674 {x y l : Γ} (hx : x ≤ l) (hy : y ≤ l) (hl : l ≤ 1) {a b : ℕ}
    (h : a ≠ 0 ∨ b ≠ 0) : x ^ a * y ^ b ≤ l := by
  rcases h with h | h
  · calc x ^ a * y ^ b ≤ l * 1 :=
          mul_le_mul' ((pow_le_of_le_one zero_le (hx.trans hl) h).trans hx)
            (w165843 hy hl b)
      _ = l := mul_one l
  · calc x ^ a * y ^ b ≤ 1 * l :=
          mul_le_mul' (w165843 hx hl a) ((pow_le_of_le_one zero_le (hy.trans hl) h).trans hy)
      _ = l := one_mul l

theorem w552977 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l) : v (MvPolynomial.aeval ![s, t, y] Φ) ≤ l := by
  rw [w974889]
  apply Valuation.map_sum_le
  intro m _
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  by_cases hm : m = 0
  · subst hm
    simpa using h0
  have h3 : (m 0 ≠ 0 ∨ m 1 ≠ 0) ∨ m 2 ≠ 0 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hm
    ext i
    fin_cases i <;> simp [hc.1.1, hc.1.2, hc.2]
  calc v (algebraMap _ F (Φ.coeff m)) * (v s ^ m 0 * v t ^ m 1 * v y ^ m 2)
      ≤ 1 * l := by
        apply mul_le_mul' (hint m)
        rcases h3 with h3 | h3
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ l * 1 :=
                mul_le_mul' (w010674 hs ht hl h3) (w165843 hy hl _)
            _ = l := mul_one l
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ 1 * l :=
                mul_le_mul' (mul_le_one' (w165843 hs hl _) (w165843 ht hl _))
                  ((pow_le_of_le_one zero_le (hy.trans hl) h3).trans hy)
            _ = l := one_mul l
    _ = l := one_mul l

theorem w311428 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    {v : Valuation F Γ} {l : Γ} (hl : l ≤ 1) {x y : F} (hx : v x ≤ l) (hy : v y ≤ l) (k : ℕ) :
    v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ 1 ∧
      (2 ≤ k → v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ l) := by
  constructor
  · apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (w165843 hy hl _) (w165843 hx hl _)
  · intro hk
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow, map_pow]
    apply w010674 hy hx hl
    rw [Finset.mem_range] at hi
    omega

theorem w881942 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t x y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hx : v x ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) :
    v (MvPolynomial.aeval ![s, t, y] Φ - MvPolynomial.aeval ![s, t, x] Φ) ≤ l * v (y - x) := by
  rw [w974889, w974889, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have e : algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) -
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * x ^ m 2) =
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1) *
        (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) * (y - x) := by
    rw [mul_assoc _ _ (y - x), Commute.geom_sum₂_mul (Commute.all _ _)]
    ring
  rw [e, map_mul (v) _ (y - x)]
  refine mul_le_mul' ?_ le_rfl
  have hst : v (s ^ m 0 * t ^ m 1) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (w165843 hs hl _) (w165843 ht hl _)
  obtain ⟨g1, g2⟩ := w311428 (p := p) hl hx hy (m 2)
  rw [map_mul, map_mul]
  by_cases w532320 : m 2 = 0
  · simp [w532320]
  by_cases w578897 : m 2 = 1
  · have hG : (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) = 1 := by simp [w578897]
    rw [hG, Valuation.map_one, mul_one]
    by_cases hab : m 0 = 0 ∧ m 1 = 0
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [hab.1, hab.2, w578897]
      rw [hm] at hst ⊢
      exact (mul_le_mul' h1 hst).trans (le_of_eq (mul_one l))
    · have h2 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by tauto
      have := w010674 hs ht hl h2
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul' (hint m) this).trans (le_of_eq (one_mul l))
  · have := g2 (by omega)
    calc _ ≤ 1 * 1 * l := mul_le_mul' (mul_le_mul' (hint m) hst) this
      _ = l := by rw [one_mul, one_mul]

theorem w781592 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t η : F} (w432456 : η = MvPolynomial.aeval ![s, t, η] Φ) (hs : v s ≤ l) (ht : v t ≤ l)
    (hη : v η ≤ l) (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) (N : ℕ) :
    v ((fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ∧
      v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ^ N := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id, map_zero, sub_zero, pow_zero]
    exact ⟨zero_le, hη.trans hl⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨w552977 hl hs ht ih.1 hint h0, ?_⟩
    have := w881942 hl hs ht ih.1 hη hint h1
    rw [← w432456] at this
    calc _ ≤ l * v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) := this
      _ ≤ l * l ^ N := mul_le_mul' le_rfl ih.2
      _ = l ^ (N + 1) := (pow_succ' l N).symm

theorem w320825 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) {s t : F}
    (hs : s ∈ A) (ht : t ∈ A) (N : ℕ) :
    (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0 ∈ A := by
  induction N with
  | zero => exact zero_mem A
  | succ N ih =>
    rw [Function.iterate_succ_apply', w974889]
    exact sum_mem fun m _ => mul_mem (IntermediateField.algebraMap_mem A _)
      (mul_mem (mul_mem (pow_mem hs _) (pow_mem ht _)) (pow_mem ih _))

theorem w086528 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w861562 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {a ρ : PadicAlgCl p} (ha : w668408 c a ρ) {v : Valuation F Γ}
    (w573381 : w360382 z η a ρ v) :
    ∃ l : Γ, l < 1 ∧ w875373 l = 0 ∧ ∀ N, v (η -
      (fun y => MvPolynomial.aeval ![z, algebraMap _ F c / z, y] Φ)^[N] 0) ≤ l ^ N := by
  obtain ⟨hz, hcz⟩ := w585225 w573381 ha
  have h0 : v (algebraMap _ F (Φ.coeff 0)) < 1 := by
    have := w746409 w573381.1 w573381.2.1 (s := Φ.coeff 0) (t := 1) (by simpa using hE.zero)
    simpa using this
  have h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    have := w746409 w573381.1 w573381.2.1 (s := Φ.coeff (Finsupp.single 2 1)) (t := 1)
      (by simpa using hE.one)
    simpa using this
  have hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    have := w761354 w573381.1 w573381.2.1 (s := Φ.coeff m) (t := 1) (by simpa using hE.int m)
    simpa using this
  refine ⟨max (max (v z) (v (algebraMap _ F c / z))) (max (v η)
    (max (v (algebraMap _ F (Φ.coeff 0))) (v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
    max_lt (max_lt hz hcz) (max_lt w573381.2.2.2 (max_lt h0 h1)),
    w086528 (w086528 (w573381.1 _) (w573381.1 _))
      (w086528 (w573381.1 _) (w086528 (w573381.1 _) (w573381.1 _))), fun N => ?_⟩
  have hl := (max_lt (max_lt hz hcz) (max_lt w573381.2.2.2 (max_lt h0 h1))).le
  exact (w781592 hl hE.root
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) hint
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) N).2

theorem w231295 {F : Type} [Field F] (v : Valuation F Γ) (g1 g2 : F) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h1 h2 : F, v (g1 - h1) < δ → v (g2 - h2) < δ →
      v (g1 * g2 - h1 * h2) < ε := by
  have hM1 : (1 : Γ) ≤ max 1 (max (v g1) (v g2)) := le_max_left _ _
  have hM : max 1 (max (v g1) (v g2)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have key : ∀ d, d < ε * (max 1 (max (v g1) (v g2)))⁻¹ →
      max 1 (max (v g1) (v g2)) * d < ε := by
    intro d hd
    calc max 1 (max (v g1) (v g2)) * d
        < max 1 (max (v g1) (v g2)) * (ε * (max 1 (max (v g1) (v g2)))⁻¹) :=
          mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hM)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  refine ⟨min 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹), ?_, ?_⟩
  · rcases min_choice 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact mul_ne_zero hε (inv_ne_zero hM)
  intro h1 h2 d1 d2
  have e : g1 * g2 - h1 * h2 = g1 * (g2 - h2) + (g1 - h1) * h2 := by ring
  have w004599 : v h2 ≤ max 1 (max (v g1) (v g2)) := by
    have : h2 = g2 - (g2 - h2) := by ring
    rw [this]
    apply Valuation.map_sub_le
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_of_lt (lt_of_lt_of_le d2 (min_le_left _ _))) hM1
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc v g1 * v (g2 - h2) ≤ max 1 (max (v g1) (v g2)) * v (g2 - h2) :=
          mul_le_mul' (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      _ < ε := key _ (lt_of_lt_of_le d2 (min_le_right _ _))
  · rw [map_mul, mul_comm]
    calc v h2 * v (g1 - h1) ≤ max 1 (max (v g1) (v g2)) * v (g1 - h1) :=
          mul_le_mul' w004599 le_rfl
      _ < ε := key _ (lt_of_lt_of_le d1 (min_le_right _ _))

theorem w725778 {F : Type} [Field F] (v : Valuation F Γ) {g : F} (hg : g ≠ 0) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h : F, v (g - h) < δ → h ≠ 0 ∧ v (g⁻¹ - h⁻¹) < ε := by
  have hm : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨min (v g) (ε * (v g * v g)), ?_, ?_⟩
  · rcases min_choice (v g) (ε * (v g * v g)) with h | h <;> rw [h]
    · exact hm
    · exact mul_ne_zero hε (mul_ne_zero hm hm)
  intro h d
  have w735866 : v h = v g := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le d (min_le_left _ _)
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w735866
    exact hm w735866.symm
  refine ⟨hh, ?_⟩
  rw [inv_sub_inv hg hh, div_eq_mul_inv, map_mul, map_inv₀, map_mul, w735866,
    Valuation.map_sub_swap]
  exact mul_inv_lt_of_lt_mul₀ (lt_of_lt_of_le d (min_le_right _ _))

theorem w404841 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (w w' : Valuation F Γ) (T : Set F)
    (hT : ∀ g ∈ T, ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε) :
    ∀ g ∈ IntermediateField.adjoin (PadicAlgCl p) T, ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε := by
  have w579418 : ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w ((0 : F) - h) < ε ∧ w' ((0 : F) - h) < ε :=
    fun ε hε => ⟨0, zero_mem A, by simp [zero_lt_iff.2 hε]⟩
  have w159613 : ∀ w930011 w196474 : Γ, w930011 ≠ 0 → w196474 ≠ 0 → min w930011 w196474 ≠ 0 := by
    intro w930011 w196474 h1 h2
    rcases min_choice w930011 w196474 with h | h <;> rw [h] <;> assumption
  let S : IntermediateField (PadicAlgCl p) F :=
    { carrier := {g | ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε}
      mul_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨w930011, hδ1, w456038⟩ := w231295 w g1 g2 hε
        obtain ⟨w196474, hδ2, w475049⟩ := w231295 w' g1 g2 hε
        obtain ⟨h1, m1, a1, w747348⟩ := hg1 _ (w159613 w930011 w196474 hδ1 hδ2)
        obtain ⟨h2, w066881, a2, w583709⟩ := hg2 _ (w159613 w930011 w196474 hδ1 hδ2)
        exact ⟨h1 * h2, mul_mem m1 w066881,
          w456038 h1 h2 (lt_of_lt_of_le a1 (min_le_left _ _)) (lt_of_lt_of_le a2 (min_le_left _ _)),
          w475049 h1 h2 (lt_of_lt_of_le w747348 (min_le_right _ _)) (lt_of_lt_of_le w583709 (min_le_right _ _))⟩
      one_mem' := by
        intro ε hε
        exact ⟨1, one_mem A, by simp [zero_lt_iff.2 hε]⟩
      add_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨h1, m1, a1, w747348⟩ := hg1 _ hε
        obtain ⟨h2, w066881, a2, w583709⟩ := hg2 _ hε
        have e : g1 + g2 - (h1 + h2) = (g1 - h1) + (g2 - h2) := by ring
        exact ⟨h1 + h2, add_mem m1 w066881, by rw [e]; exact Valuation.map_add_lt _ a1 a2,
          by rw [e]; exact Valuation.map_add_lt _ w747348 w583709⟩
      zero_mem' := w579418
      algebraMap_mem' := by
        intro t ε hε
        exact ⟨algebraMap _ F t, IntermediateField.algebraMap_mem A t,
          by simp [zero_lt_iff.2 hε]⟩
      inv_mem' := by
        intro g hg ε hε
        by_cases h0 : g = 0
        · rw [h0, inv_zero]
          exact w579418 ε hε
        obtain ⟨w930011, hδ1, w456038⟩ := w725778 w h0 hε
        obtain ⟨w196474, hδ2, w475049⟩ := w725778 w' h0 hε
        obtain ⟨h, m, a, b⟩ := hg _ (w159613 w930011 w196474 hδ1 hδ2)
        obtain ⟨hh, a'⟩ := w456038 h (lt_of_lt_of_le a (min_le_left _ _))
        exact ⟨h⁻¹, inv_mem m, a', (w475049 h (lt_of_lt_of_le b (min_le_right _ _))).2⟩ }
  intro g hg
  have hle : IntermediateField.adjoin (PadicAlgCl p) T ≤ S :=
    IntermediateField.adjoin_le_iff.2 (fun g hg => hT g hg)
  exact hle hg

theorem w357663 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a ρ b σ : PadicAlgCl p} (ha : w668408 c a ρ) (hb : w668408 c b σ)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) {w w' : Valuation F Γ} (hw : w360382 z η a ρ w)
    (hw' : w360382 z η b σ w') : w = w' := by
  have w401770 : ρ ≠ 0 := ha.2.1
  have w732630 : σ ≠ 0 := hb.2.1
  have w338755 : z ∈ (PadicAlgCl p)⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
  have w970366 : algebraMap (PadicAlgCl p) F c / z ∈ (PadicAlgCl p)⟮z⟯ :=
    div_mem (IntermediateField.algebraMap_mem _ c) w338755
  have hA : ∀ h ∈ (PadicAlgCl p)⟮z⟯, w h = w' h := by
    intro h hh
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ h).1 hh
    rw [map_div₀, map_div₀, w579085 hw hw' w401770 w732630 hr hab r,
      w579085 hw hw' w401770 w732630 hr hab s]
  obtain ⟨l1, w239942, w122121, w456038⟩ := w861562 hE ha hw
  obtain ⟨w079641, w667311, w687105, w475049⟩ := w861562 hE hb hw'
  have hT : ∀ g ∈ ({z, η} : Set F), ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ (PadicAlgCl p)⟮z⟯, w (g - h) < ε ∧ w' (g - h) < ε := by
    intro g hg ε hε
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · refine ⟨z, w338755, ?_⟩
      rw [hg, sub_self]
      simp [zero_lt_iff.2 hε]
    · rw [hg]
      obtain ⟨w966260, hN1⟩ := w187100 w239942 w122121 hε
      obtain ⟨N2, hN2⟩ := w187100 w667311 w687105 hε
      refine ⟨_, w320825 _ Φ w338755 w970366 (max w966260 N2), ?_, ?_⟩
      · exact lt_of_le_of_lt ((w456038 _).trans
          (pow_le_pow_right_of_le_one' w239942.le (le_max_left _ _))) hN1
      · exact lt_of_le_of_lt ((w475049 _).trans
          (pow_le_pow_right_of_le_one' w667311.le (le_max_right _ _))) hN2
  refine Valuation.ext fun g => ?_
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgmem : g ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  have hm : min (w g) (w' g) ≠ 0 := by
    rcases min_choice (w g) (w' g) with h | h <;> rw [h]
    · exact (Valuation.ne_zero_iff w).2 hg0
    · exact (Valuation.ne_zero_iff w').2 hg0
  obtain ⟨h, w147219, d1, d2⟩ := w404841 _ w w' _ hT g hgmem _ hm
  have e1 : w h = w g := Valuation.map_eq_of_sub_lt w
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d1 (min_le_left _ _))
  have e2 : w' h = w' g := Valuation.map_eq_of_sub_lt w'
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d2 (min_le_right _ _))
  rw [← e1, ← e2, hA h w147219]

def w691009 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w914508 (r s : ℝ) : w691009 (r + s) = w691009 r * w691009 s := by
  unfold w691009
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem w512214 (r s : ℝ) : w691009 r < w691009 s ↔ r < s := by
  unfold w691009
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem w325363 (r s : ℝ) : w691009 r ≤ w691009 s ↔ r ≤ s := by
  rw [← not_lt, w512214, not_lt]

theorem w653404 (r : ℝ) : w691009 r ≠ 0 := WithZero.coe_ne_zero

theorem w615767 : w691009 0 = 1 := rfl

theorem w997538 (r : ℝ) (n : ℕ) : w691009 r ^ n = w691009 (n * r) := by
  induction n with
  | zero => simp [w615767]
  | succ n ih =>
    rw [pow_succ, ih, ← w914508]
    congr 1
    push_cast
    ring

theorem w025106 (γ : Γ) (h0 : γ ≠ 0) (h : w875373 γ = 0) : γ = w691009 (w553964 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold w875373 at h
  unfold w553964 w691009
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  congr 1
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · exact h2

theorem w620434 (γ : Γ) (h : w875373 γ = 0) : ∃ a : ℝ, γ ≤ w691009 a := by
  by_cases h0 : γ = 0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  · exact ⟨w553964 γ, (w025106 γ h0 h).le⟩

theorem w968548 {x y c : Γ} (hc : c ≠ 0) (h : x < y) : x * c < y * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem w866401 (L : Γ) (hL : L < 1) (w088828 : w875373 L = 0) (s : ℝ) :
    ∃ n : ℕ, L ^ (n + 1) < w691009 s := by
  by_cases h0 : L = 0
  · exact ⟨0, by rw [h0, zero_pow (by norm_num)]; exact zero_lt_iff.2 (w653404 s)⟩
  have hL' := w025106 L h0 w088828
  have hneg : w553964 L < 0 := by
    rw [hL', ← w615767, w512214] at hL
    exact hL
  obtain ⟨n, hn⟩ := exists_nat_gt (s / w553964 L)
  refine ⟨n, ?_⟩
  rw [hL', w997538, w512214]
  have h1 : s = s / w553964 L * w553964 L := (div_mul_cancel₀ s hneg.ne).symm
  have h2 : (n : ℝ) * w553964 L < s / w553964 L * w553964 L := mul_lt_mul_of_neg_right hn hneg
  push_cast
  linarith

def w542815 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (w088828 : ∀ g, w875373 (w g) = 0) (R : IntermediateField K F) : IntermediateField K F where
  carrier := {g | ∀ s : ℝ, ∃ r ∈ R, w (g - r) < w691009 s}
  mul_mem' := by
    intro g h hg hh s
    obtain ⟨A1, hA1⟩ := w620434 _ (w088828 g)
    obtain ⟨A2, hA2⟩ := w620434 _ (w088828 h)
    set A := max A1 A2
    have hgA : w g ≤ w691009 A := hA1.trans ((w325363 _ _).2 (le_max_left _ _))
    have w147219 : w h ≤ w691009 A := hA2.trans ((w325363 _ _).2 (le_max_right _ _))
    obtain ⟨r2, w808437, w367731⟩ := hh (min (s - A) A)
    have w536436 : w (h - r2) < w691009 (s - A) :=
      w367731.trans_le ((w325363 _ _).2 (min_le_left _ _))
    have w307693 : w (h - r2) < w691009 A :=
      w367731.trans_le ((w325363 _ _).2 (min_le_right _ _))
    have w979147 : w r2 ≤ w691009 A := by
      have : r2 = h - (h - r2) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le w147219 w307693.le)
    obtain ⟨r1, w409223, hr1⟩ := hg (s - A)
    refine ⟨r1 * r2, mul_mem w409223 w808437, ?_⟩
    have e : g * h - r1 * r2 = g * (h - r2) + r2 * (g - r1) := by ring
    have hs : w691009 A * w691009 (s - A) = w691009 s := by
      rw [← w914508]; congr 1; ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc w g * w (h - r2) ≤ w691009 A * w (h - r2) := mul_le_mul' hgA le_rfl
        _ = w (h - r2) * w691009 A := mul_comm _ _
        _ < w691009 (s - A) * w691009 A := w968548 (w653404 _) w536436
        _ = w691009 s := by rw [mul_comm, hs]
    · rw [map_mul]
      calc w r2 * w (g - r1) ≤ w691009 A * w (g - r1) := mul_le_mul' w979147 le_rfl
        _ = w (g - r1) * w691009 A := mul_comm _ _
        _ < w691009 (s - A) * w691009 A := w968548 (w653404 _) hr1
        _ = w691009 s := by rw [mul_comm, hs]
  one_mem' := fun s => ⟨1, one_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (w653404 s)⟩
  add_mem' := by
    intro g h hg hh s
    obtain ⟨r1, w409223, hr1⟩ := hg s
    obtain ⟨r2, w808437, w367731⟩ := hh s
    refine ⟨r1 + r2, add_mem w409223 w808437, ?_⟩
    have e : g + h - (r1 + r2) = (g - r1) + (h - r2) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hr1 w367731
  zero_mem' := fun s => ⟨0, zero_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (w653404 s)⟩
  algebraMap_mem' := fun t s => ⟨algebraMap K F t, R.algebraMap_mem t, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (w653404 s)⟩
  inv_mem' := by
    intro g hg s
    by_cases w586492 : g = 0
    · exact ⟨0, zero_mem _, by
        rw [w586492, inv_zero, sub_self, map_zero]; exact zero_lt_iff.2 (w653404 s)⟩
    have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
    set b := w553964 (w g)
    have hb : w g = w691009 b := w025106 _ hw0 (w088828 g)
    obtain ⟨r, hrR, hr⟩ := hg (min b (s + b + b))
    have hr1 : w (g - r) < w g := by
      rw [hb]; exact hr.trans_le ((w325363 _ _).2 (min_le_left _ _))
    have w367731 : w (r - g) < w691009 (s + b + b) := by
      rw [Valuation.map_sub_swap]
      exact hr.trans_le ((w325363 _ _).2 (min_le_right _ _))
    have hrw : w r = w g := Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hr1)
    have w575353 : r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrw; exact hw0 hrw.symm
    refine ⟨r⁻¹, inv_mem hrR, ?_⟩
    have e : g⁻¹ - r⁻¹ = (r - g) * (g⁻¹ * r⁻¹) := by field_simp
    have hinv : (w691009 b)⁻¹ = w691009 (-b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← w914508, add_neg_cancel, w615767]
    have w573381 : w (g⁻¹ * r⁻¹) = w691009 (-b - b) := by
      rw [map_mul, map_inv₀, map_inv₀, hrw, hb, hinv, ← w914508]
      exact congrArg _ (by ring)
    rw [e, map_mul, w573381]
    calc w (r - g) * w691009 (-b - b) < w691009 (s + b + b) * w691009 (-b - b) :=
          w968548 (w653404 _) w367731
      _ = w691009 s := by rw [← w914508]; congr 1; ring

theorem w846256 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (X Y : F)
    (hX : w X ≤ L) (hY : w Y ≤ L) (k : ℕ) : w (X ^ (k + 1) - Y ^ (k + 1)) ≤ w (X - Y) * L ^ k := by
  rw [← (Commute.all X Y).geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul' le_rfl
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow]
  calc w X ^ i * w Y ^ (k + 1 - 1 - i) ≤ L ^ i * L ^ (k + 1 - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hX i) (pow_le_pow_left' hY _)
    _ = L ^ k := by rw [← pow_add]; congr 1; omega

theorem w174415 {L x : Γ} (hL : L ≤ 1) (hx : x ≤ L) {n : ℕ} (hn : n ≠ 0) : x ^ n ≤ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  calc x ^ m * x ≤ 1 * L := mul_le_mul' (pow_le_one' (hx.trans hL) m) hx
    _ = L := one_mul L

theorem w144223 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (hL : L ≤ 1)
    (κ a b X Y : F) (i j k : ℕ) (hκ : w κ ≤ 1) (ha : w a ≤ L) (hb : w b ≤ L) (hX : w X ≤ L)
    (hY : w Y ≤ L) (hc : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 1 ∨ w κ ≤ L) :
    w (κ * a ^ i * b ^ j * (X ^ k - Y ^ k)) ≤ L * w (X - Y) := by
  cases k with
  | zero => simp
  | succ k =>
    have key : w κ * w a ^ i * w b ^ j * L ^ k ≤ L := by
      have h1 : w a ^ i ≤ 1 := pow_le_one' (ha.trans hL) i
      have h2 : w b ^ j ≤ 1 := pow_le_one' (hb.trans hL) j
      have h3 : L ^ k ≤ 1 := pow_le_one' hL k
      rcases hc with hi | hj | hk | hκ'
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * L * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ (w174415 hL ha hi)) h2) h3
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * 1 * L * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) (w174415 hL hb hj)) h3
          _ = L := by simp
      · have w532320 : k ≠ 0 := by omega
        calc w κ * w a ^ i * w b    ^ j * L ^ k ≤ 1 * 1 * 1 * L :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) h2) (w174415 hL le_rfl w532320)
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ L * 1 * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ' h1) h2) h3
          _ = L := by simp
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w κ * w a ^ i * w b ^ j * w (X ^ (k + 1) - Y ^ (k + 1))
        ≤ w κ * w a ^ i * w b ^ j * (w (X - Y) * L ^ k) :=
          mul_le_mul' le_rfl (w846256 w X Y hX hY k)
      _ = (w κ * w a ^ i * w b ^ j * L ^ k) * w (X - Y) := by ac_rfl
      _ ≤ L * w (X - Y) := mul_le_mul' key le_rfl

theorem w532160 {R F : Type} [CommRing R] [Field F] [Algebra R F] (w : Valuation F Γ)
    {L : Γ} (hL : L ≤ 1) (Φ : MvPolynomial (Fin 3) R)
    (w639332 : ∀ m, w (algebraMap R F (Φ.coeff m)) ≤ 1)
    (h1 : w (algebraMap R F (Φ.coeff (Finsupp.single 2 1))) ≤ L) (z c' X Y : F) (hz : w z ≤ L)
    (hc : w c' ≤ L) (hX : w X ≤ L) (hY : w Y ≤ L) :
    w (MvPolynomial.aeval ![z, c', X] Φ - MvPolynomial.aeval ![z, c', Y] Φ) ≤ L * w (X - Y) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro d _
  have e : algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', X] i ^ d i) -
      algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', Y] i ^ d i) =
      algebraMap R F (Φ.coeff d) * z ^ d 0 * c' ^ d 1 * (X ^ d 2 - Y ^ d 2) := by
    simp [Fin.prod_univ_three]; ring
  rw [e]
  apply w144223 w hL _ _ _ _ _ _ _ _ (w639332 d) hz hc hX hY
  by_cases h0 : d 0 ≠ 0
  · exact Or.inl h0
  by_cases w860464 : d 1 ≠ 0
  · exact Or.inr (Or.inl w860464)
  by_cases h2 : d 2 ≠ 1
  · exact Or.inr (Or.inr (Or.inl h2))
  push Not at h0 w860464 h2
  have hd : d = Finsupp.single 2 1 := by
    ext i
    fin_cases i <;> simp [h0, w860464, h2]
  exact Or.inr (Or.inr (Or.inr (hd ▸ h1)))

theorem w435791 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a ρ : PadicAlgCl p} (ha : w668408 c a ρ) {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) : ∀ g (t : PadicAlgCl p), t ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      w (g - aeval z P / aeval z Q) < w (algebraMap _ F t) := by
  intro g t ht
  obtain ⟨w088828, hnorm, w685657, hη⟩ := hw
  have w713276 : ∀ s : PadicAlgCl p, s ≠ 0 → w (algebraMap _ F s) ≠ 0 := fun s hs =>
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)
  have w107972 : ∀ s : PadicAlgCl p, s ≠ 0 →
      w (algebraMap _ F s) = w691009 (Real.log ‖s‖) := by
    intro s hs
    rw [w025106 _ (w713276 s hs) (w088828 _), hnorm]
  have hmono : ∀ s u : PadicAlgCl p, ‖s‖ < ‖u‖ →
      w (algebraMap _ F s) < w (algebraMap _ F u) := by
    intro s u h
    have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg s).trans_lt h)
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_lt_iff.2 (w713276 u hu)
    rw [w107972 s hs, w107972 u hu, w512214]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h
  have w399561 : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → w (algebraMap _ F s) ≤ 1 := by
    intro s h
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_le
    rw [w107972 s hs, ← w615767, w325363]
    exact Real.log_nonpos (norm_nonneg _) h
  have w242314 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → w (algebraMap _ F s) < 1 := by
    intro s h
    have := hmono s 1 (by rwa [norm_one])
    rwa [map_one, map_one] at this
  have w350689 : ‖a‖ < 1 := by
    rcases ha.1 with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have w401770 : ρ ≠ 0 := ha.2.1
  have w100184 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 w401770
  have w081952 : w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
    have := w685657 Polynomial.X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at this
    exact this
  have hzeq : z = algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) +
      algebraMap _ F a := by
    field_simp; ring
  have w922698 : w z < 1 := by
    rw [hzeq]
    apply Valuation.map_add_lt
    · rw [map_mul, w081952, mul_one]; exact w242314 _ ha.2.2.1
    · exact w242314 _ w350689
  have hzρ : z = z / algebraMap _ F ρ * algebraMap _ F ρ := by field_simp
  have hP := w685657 (Polynomial.X + Polynomial.C (a / ρ))
  have w000881 : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ)
      (Polynomial.X + Polynomial.C (a / ρ)) = z / algebraMap _ F ρ := by
    rw [map_add, aeval_X, aeval_C, map_div₀]; field_simp; ring
  rw [w000881] at hP
  have hb1 : 1 ≤ w (z / algebraMap _ F ρ) := by
    have w632446 : 1 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp
    have := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) w632446
    rw [← hP] at this
    simpa using this
  have w792359 : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    have w992234 : 0 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp [ha0, w401770]
    have w055743 := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) w992234
    rw [← hP] at w055743
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at w055743
    calc w (algebraMap _ F a) = w (algebraMap _ F (a / ρ)) * w (algebraMap _ F ρ) := by
          rw [← map_mul, ← map_mul, div_mul_cancel₀ _ w401770]
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' w055743 le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have w289000 : w (algebraMap _ F ρ) ≤ w z := by
    calc w (algebraMap _ F ρ) = 1 * w (algebraMap _ F ρ) := (one_mul _).symm
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb1 le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hc' : w (algebraMap _ F c / z) < 1 := by
    have hcz : w (algebraMap _ F c) < w z := by
      rcases lt_max_iff.1 ha.2.2.2 with h | h
      · exact (hmono _ _ h).trans_le w792359
      · exact (hmono _ _ h).trans_le w289000
    have w333658 : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcz
      exact (not_lt.2 zero_le) hcz
    by_contra w112245
    have w718143 : 1 ≤ w (algebraMap _ F c / z) := not_lt.1 w112245
    have : w z ≤ w (algebraMap _ F c) := by
      calc w z = 1 * w z := (one_mul _).symm
        _ ≤ w (algebraMap _ F c / z) * w z := mul_le_mul' w718143 le_rfl
        _ = w (algebraMap _ F c) := by rw [← map_mul, div_mul_cancel₀ _ w333658]
    exact (not_lt.2 this) hcz
  have w978027 : ∀ x y : F, ∃ u, max (w x) (w y) = w u := fun x y => by
    rcases max_choice (w x) (w y) with h | h
    exacts [⟨x, h⟩, ⟨y, h⟩]
  obtain ⟨u1, hu1⟩ := w978027 z (algebraMap _ F c / z)
  obtain ⟨w780697, hu2⟩ := w978027 η (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))
  obtain ⟨u, hu⟩ := w978027 u1 w780697
  set L := max (max (w z) (w (algebraMap _ F c / z)))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with w842274
  have w831488 : L < 1 := max_lt (max_lt w922698 hc') (max_lt hη (w242314 _ hE.one))
  have w511612 : w875373 L = 0 := by rw [w842274, hu1, hu2, hu]; exact w088828 u
  have w642148 : L ≤ 1 := w831488.le
  have w811480 : w z ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have w916902 : w (algebraMap _ F c / z) ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have w794970 : w η ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have w709706 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ L :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have w639332 : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => w399561 _ (hE.int m)
  let f : F → F := fun X => MvPolynomial.aeval ![z, algebraMap _ F c / z, X] Φ
  let x : ℕ → F := fun n => f^[n] 0
  have hxs : ∀ n, x (n + 1) = f (x n) := fun n => Function.iterate_succ_apply' f n 0
  have hx0 : x 0 = 0 := rfl
  have w432456 : f η = η := hE.root.symm
  have hx : ∀ n, w (η - x n) ≤ L ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hx0] using w794970
    | succ n ih =>
      have hxn : w (x n) ≤ L := by
        have e : x n = η - (η - x n) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans
          (max_le w794970 (ih.trans (w174415 w642148 le_rfl (Nat.succ_ne_zero n))))
      rw [hxs]
      calc w (η - f (x n)) = w (f η - f (x n)) := by rw [w432456]
        _ ≤ L * w (η - x n) :=
          w532160 w w642148 Φ w639332 w709706 z _ η (x n) w811480 w916902 w794970 hxn
        _ ≤ L * L ^ (n + 1) := mul_le_mul' le_rfl ih
        _ = L ^ (n + 1 + 1) := by rw [pow_succ' L (n + 1)]
  have hxR : ∀ n, x n ∈ (PadicAlgCl p)⟮z⟯ := by
    intro n
    induction n with
    | zero => rw [hx0]; exact zero_mem _
    | succ n ih =>
      rw [hxs]
      have hsub : Algebra.adjoin (PadicAlgCl p) (Set.range ![z, algebraMap _ F c / z, x n]) ≤
          ((PadicAlgCl p)⟮z⟯).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact mem_adjoin_simple_self _ z
        · show _ ∈ (PadicAlgCl p)⟮z⟯
          exact div_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ z)
        · exact ih
      exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨Φ, rfl⟩)
  have w005232 : (PadicAlgCl p)⟮z, η⟯ ≤ w542815 w w088828 (PadicAlgCl p)⟮z⟯ := by
    rw [adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy
    · show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮y⟯, w (y - r) < w691009 s
      intro s
      exact ⟨y, mem_adjoin_simple_self _ y, by
        rw [sub_self, map_zero]; exact zero_lt_iff.2 (w653404 s)⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (η - r) < w691009 s
      intro s
      obtain ⟨n, hn⟩ := w866401 L w831488 w511612 s
      exact ⟨x n, hxR n, (hx n).trans_lt hn⟩
  have hg : g ∈ w542815 w w088828 (PadicAlgCl p)⟮z⟯ :=
    w005232 (by rw [hE.gen]; exact IntermediateField.mem_top)
  obtain ⟨r, hrR, hr⟩ := (show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (g - r) < w691009 s
    from hg) (Real.log ‖t‖)
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff _ r).1 hrR
  refine ⟨P, Q, ?_⟩
  rw [← hPQ, w107972 t ht]
  exact hr

theorem w323143 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [w553964]

theorem w501411 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [w875373]

theorem w743311 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w323143, w323143, w323143]
  rfl

theorem w440101 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w323143, w323143] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem w085360 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : w875373 x = w875373 y)
    (h : w553964 x ≤ w553964 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w323143, w323143] at h
  rw [w501411, w501411, neg_inj] at ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, ho.le⟩

theorem w688280 {x : Γ} (hx : x ≠ 0) (ho : w875373 x = 0) (h : x < 1) : w553964 x < 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [w323143]
  rw [w501411, neg_eq_zero] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨_, h⟩
  · simpa using h
  · simp [ho] at h

theorem w920369 : w553964 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w323143]; rfl

theorem w933687 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero => simp [w920369]
  | succ n ih => rw [pow_succ, w743311 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w314278 {lam : Γ} (w308160 : lam ≠ 0) (hl : w553964 lam < 0) (M : Γ) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ N : ℕ, lam ^ N * M < γ := by
  by_cases hM : M = 0
  · exact ⟨0, by rw [hM, mul_zero]; exact zero_lt_iff.mpr hγ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((w553964 γ - w553964 M) / w553964 lam)
  refine ⟨N, w440101 (mul_ne_zero (pow_ne_zero _ w308160) hM) hγ ?_⟩
  rw [w743311 (pow_ne_zero _ w308160) hM, w933687 w308160]
  have := (div_lt_iff_of_neg hl).mp hN
  linarith

theorem w061917 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ ≤ ‖t‖) : w (algebraMap _ F s) ≤ w (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.mp (by simpa using h))
  apply w085360 ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht)) (by rw [h0, h0])
  rw [h1, h1]
  exact Real.log_le_log (norm_pos_iff.mpr hs) h

theorem w785140 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ}
    (h1 : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : w (algebraMap _ F s) < w (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  apply w440101 ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  rw [h1, h1]
  exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem w199265 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (v.map_add _ _).trans (max_le ih v.map_one.le)

theorem w900126 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : w360382 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) (P : (PadicAlgCl p)[X]) :
    w (D (aeval z P) * algebraMap _ F ρ) ≤ w (aeval z P) * w (D z) := by
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hz : aeval T (C ρ * X + C a) = z := by
    simp only [map_add, map_mul, aeval_C, aeval_X, hT]
    field_simp
    ring
  set P' := P.comp (C ρ * X + C a)
  have hP : aeval z P = aeval T P' := by rw [aeval_comp, hz]
  have w432260 : D T * algebraMap _ F ρ = D z := by
    have e : T = algebraMap _ F ρ⁻¹ * (z - algebraMap _ F a) := by
      rw [hT, map_inv₀, div_eq_inv_mul]
    rw [e, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_sub, D.map_algebraMap, sub_zero,
      map_inv₀, mul_comm, ← mul_assoc, mul_inv_cancel₀ w694965, one_mul]
  rw [hP, D.map_aeval, smul_eq_mul, mul_assoc, w432260, map_mul]
  gcongr
  rw [hw.2.2.1, hw.2.2.1]
  apply Finset.sup_le
  intro n _
  rw [coeff_derivative]
  calc w (algebraMap _ F (P'.coeff (n + 1) * (n + 1)))
      = w (algebraMap _ F (P'.coeff (n + 1))) * w ((n + 1 : ℕ) : F) := by
        rw [map_mul, map_mul]; push_cast; rfl
    _ ≤ w (algebraMap _ F (P'.coeff (n + 1))) * 1 := by gcongr; exact w199265 w _
    _ = w (algebraMap _ F (P'.coeff (n + 1))) := mul_one _
    _ ≤ _ := by
        by_cases hc : P'.coeff (n + 1) = 0
        · simp [hc]
        · exact Finset.le_sup (f := fun n => w (algebraMap _ F (P'.coeff n)))
            (mem_support_iff.mpr hc)

theorem w748809 {K F : Type} [Field K] [Field F] [Algebra K F] {w : Valuation F Γ}
    (D : Derivation K F F) (s : F) (d : Γ) {A B : F}
    (hA : w (D A * s) ≤ w A * d) (hB : w (D B * s) ≤ w B * d) :
    w (D (A / B) * s) ≤ w (A / B) * d := by
  by_cases hB0 : B = 0
  · simp [hB0]
  have hwB : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  have e : D (A / B) * s = B⁻¹ ^ 2 * (B * (D A * s) - A * (D B * s)) := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have h2 : w (B * (D A * s) - A * (D B * s)) ≤ w B * (w A * d) := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul_right hA _
    · rw [map_mul]
      calc w A * w (D B * s) ≤ w A * (w B * d) := mul_le_mul_right hB _
        _ = w B * (w A * d) := mul_left_comm _ _ _
  rw [e, map_mul, map_pow, map_div₀, map_inv₀]
  calc (w B)⁻¹ ^ 2 * w (B * (D A * s) - A * (D B * s))
      ≤ (w B)⁻¹ ^ 2 * (w B * (w A * d)) := mul_le_mul_right h2 _
    _ = w A / w B * d := by
        rw [pow_two, mul_assoc, ← mul_assoc (w B)⁻¹ (w B), inv_mul_cancel₀ hwB, one_mul,
          div_eq_mul_inv]
        ac_rfl

theorem w247327 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : w360382 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) :
    ∀ r ∈ IntermediateField.adjoin (PadicAlgCl p) {z},
      w (D r * algebraMap _ F ρ) ≤ w r * w (D z) := by
  intro r hr
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ r).mp hr
  exact w748809 D _ _ (w900126 hρ hw D P) (w900126 hρ hw D Q)

theorem w861655 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {w : Valuation F Γ} (ha : w668408 c a ρ)
    (hw : w360382 z η a ρ w) :
    w z < 1 ∧ w (algebraMap _ F c / z) < 1 ∧ w z ≠ 0 := by
  obtain ⟨_, h1, hg, -⟩ := hw
  obtain ⟨haI, hρ, w653026, hc⟩ := ha
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have w650175 : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
  have w857782 : w T = 1 := by simpa [support_X] using hg X
  have w350689 : ‖a‖ < 1 := by
    rcases haI with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have w247127 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1 := fun t ht => by
    simpa using w785140 h1 (t := 1) (by simpa using ht)
  have hzρ : w (algebraMap _ F ρ) ≤ w z := by
    have e : z = algebraMap _ F ρ * aeval T (X + C (a / ρ)) := by
      simp only [map_add, aeval_X, aeval_C, map_div₀]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 1 ∈ (X + C (a / ρ)).support := by rw [Polynomial.mem_support_iff]; simp [coeff_X]
    calc (1 : Γ) = w (algebraMap _ F ((X + C (a / ρ)).coeff 1)) := by simp [coeff_X]
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C (a / ρ)).coeff n))) hm
  have hza : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha' : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have e : z = algebraMap _ F a * aeval T (C (ρ / a) * X + 1) := by
      simp only [map_add, map_mul, aeval_X, aeval_C, map_div₀, map_one]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 0 ∈ (C (ρ / a) * X + 1).support := by rw [Polynomial.mem_support_iff]; simp
    calc (1 : Γ) = w (algebraMap _ F ((C (ρ / a) * X + 1).coeff 0)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((C (ρ / a) * X + 1).coeff n))) hm
  have w333658 : w z ≠ 0 := by
    intro h0
    have := hzρ
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact w694965 this
  refine ⟨?_, ?_, w333658⟩
  · rw [w650175]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt (w247127 a w350689) ?_)
    rw [map_mul, w857782, mul_one]; exact w247127 ρ w653026
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr w333658)]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h] at hc; exact lt_of_lt_of_le (w785140 h1 hc) hzρ
    · rw [max_eq_left h] at hc; exact lt_of_lt_of_le (w785140 h1 hc) hza

theorem w180911 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {lam : Γ}
    (hx : v x ≤ lam) (hy : v y ≤ lam) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ v (x - y) * lam ^ (n - 1) := by
  rw [← geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul_right _ _
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow, map_pow]
  have hi' : i ≤ n - 1 := by simp at hi; omega
  calc v x ^ i * v y ^ (n - 1 - i) ≤ lam ^ i * lam ^ (n - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
    _ = lam ^ (n - 1) := by rw [← pow_add]; congr 1; omega

theorem w587436 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {α N x y : F} {lam M : Γ} (k : ℕ) (hl : lam ≤ 1)
    (hα : v α ≤ 1) (w202556 : D α = 0) (hN : v N ≤ 1) (hDN : v (D N) ≤ M) (hx : v x ≤ lam)
    (hy : v y ≤ lam) (w215061 : v (D y) ≤ M) (h1 : k = 1 → v (α * N) ≤ lam) :
    v (α * N * (x ^ k - y ^ k)) ≤ lam * v (x - y) ∧
    v (D (α * N * (x ^ k - y ^ k))) ≤ max (lam * v (D x - D y)) (v (x - y) * M) := by
  have hD : ∀ W, D (α * N * W) = α * N * D W + α * W * D N := by
    intro W; rw [D.leibniz, D.leibniz, w202556]; simp only [smul_eq_mul]; ring
  have w984848 : v (α * N) ≤ 1 := by rw [map_mul]; exact mul_le_one' hα hN
  have w740289 : ∀ X, v (α * N * X) ≤ v X := fun X => by
    rw [map_mul]; exact mul_le_of_le_one_left' w984848
  have w395151 : ∀ X, v (α * X * D N) ≤ v X * M := fun X => by
    rw [map_mul, map_mul]
    exact mul_le_mul' (mul_le_of_le_one_left' hα) hDN
  rcases k with _ | _ | k
  · simp
  · simp only [zero_add, pow_one]
    refine ⟨by rw [map_mul]; exact mul_le_mul_left (h1 rfl) _, ?_⟩
    rw [hD, map_sub D]
    refine (v.map_add _ _).trans (max_le_max ?_ (w395151 _))
    rw [map_mul]; exact mul_le_mul_left (h1 rfl) _
  · have w308160 : lam ^ (k + 2 - 1) ≤ lam := pow_le_of_le_one zero_le hl (by omega)
    have hW : v (x ^ (k + 2) - y ^ (k + 2)) ≤ v (x - y) * lam :=
      (w180911 v hx hy _).trans (mul_le_mul_right w308160 _)
    refine ⟨(w740289 _).trans (by rw [mul_comm]; exact hW), ?_⟩
    have w102958 : D (x ^ (k + 2) - y ^ (k + 2)) =
        ((k + 2 : ℕ) : F) * (x ^ (k + 1) * (D x - D y) + (x ^ (k + 1) - y ^ (k + 1)) * D y) := by
      rw [map_sub D, D.leibniz_pow, D.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    rw [hD]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · refine (w740289 _).trans ?_
      rw [w102958, map_mul]
      refine (mul_le_of_le_one_left' (w199265 v _)).trans ((v.map_add _ _).trans ?_)
      refine max_le_max ?_ ?_
      · rw [map_mul, map_pow]
        refine mul_le_mul_left ?_ _
        exact (pow_le_pow_left' hx _).trans (pow_le_of_le_one zero_le hl (by omega))
      · rw [map_mul]
        refine mul_le_mul' ?_ w215061
        refine (w180911 v hx hy _).trans ?_
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hl)
    · refine (w395151 _).trans (le_max_of_le_right ?_)
      exact mul_le_mul_left (hW.trans (mul_le_of_le_one_right' hl)) _

theorem w627487 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x : F} {M : Γ} (hx : v x ≤ 1) (hD : v (D x) ≤ M) (n : ℕ) :
    v (D (x ^ n)) ≤ M := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (w199265 v n)).trans ?_
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans hD

theorem w559612 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x y : F} {M : Γ} (hx : v x ≤ 1) (hy : v y ≤ 1) (w252782 : v (D x) ≤ M)
    (w215061 : v (D y) ≤ M) : v (D (x * y)) ≤ M := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine v.map_add_le ?_ ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans w215061
  · rw [map_mul]; exact (mul_le_of_le_one_left' hy).trans w252782

theorem w375302 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (h0 : ∀ g, w875373 (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖)
    (D : Derivation (PadicAlgCl p) F F) {z c' : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) {lam M : Γ} (hl : lam ≤ 1)
    (w313712 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam)
    (hz : w z ≤ lam) (hc : w c' ≤ lam) (hDz : w (D z) ≤ M) (w058356 : w (D c') ≤ M)
    {x y : F} (hx : w x ≤ lam) (hy : w y ≤ lam) (w215061 : w (D y) ≤ M) :
    w (MvPolynomial.aeval ![z, c', x] Φ - MvPolynomial.aeval ![z, c', y] Φ) ≤ lam * w (x - y) ∧
    w (D (MvPolynomial.aeval ![z, c', x] Φ) - D (MvPolynomial.aeval ![z, c', y] Φ)) ≤
      max (lam * w (D x - D y)) (w (x - y) * M) := by
  have e : ∀ t : F, MvPolynomial.aeval ![z, c', t] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * t ^ m 2 := by
    intro t
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hsplit : ∀ m, algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * x ^ m 2 -
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * y ^ m 2 =
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * (x ^ m 2 - y ^ m 2) := fun m => by ring
  have hT : ∀ m, _ := fun m => w587436 w D (α := algebraMap _ F (Φ.coeff m))
      (N := z ^ m 0 * c' ^ m 1) (x := x) (y := y) (lam := lam) (M := M) (m 2) hl
      (by simpa using w061917 h0 h1 (t := 1) (by simpa using hint m))
      (D.map_algebraMap _)
      (by rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le (hz.trans hl)) (pow_le_one₀ zero_le (hc.trans hl)))
      (w559612 w D (by rw [map_pow]; exact pow_le_one₀ zero_le (hz.trans hl))
        (by rw [map_pow]; exact pow_le_one₀ zero_le (hc.trans hl))
        (w627487 w D (hz.trans hl) hDz _) (w627487 w D (hc.trans hl) w058356 _))
      hx hy w215061 (fun hm => ?_)
  · rw [e, e]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).1
    · rw [← map_sub D, ← Finset.sum_sub_distrib, map_sum D]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).2
  · have hα : w (algebraMap _ F (Φ.coeff m)) ≤ 1 := by
      simpa using w061917 h0 h1 (t := 1) (by simpa using hint m)
    by_cases w783849 : m 0 = 0 ∧ m 1 = 0
    · have hm' : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [w783849.1, w783849.2, hm]
      rw [w783849.1, w783849.2, pow_zero, pow_zero, mul_one, mul_one, hm']
      exact w313712
    · rw [map_mul, map_mul, map_pow, map_pow]
      refine mul_le_of_le_one_left' hα |>.trans ?_
      rcases not_and_or.mp w783849 with h | h
      · exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (hc.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hz.trans hl) h).trans hz)
      · exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (hz.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hc.trans hl) h).trans hc)

theorem w512614 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) {h1 h2 : F}
    (a1 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 - r) < γ ∧ w (D h1 - D r) < γ)
    (a2 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h2 - r) < γ ∧ w (D h2 - D r) < γ) :
    ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 * h2 - r) < γ ∧ w (D (h1 * h2) - D r) < γ := by
  intro γ hγ
  set W := max (max (max (w h1) (w h2)) (max (w (D h1)) (w (D h2)))) 1 with hW
  have w537358 : 1 ≤ W := le_max_right _ _
  have w547309 : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one w537358)
  set g' := min 1 (γ / W) with hg'
  have hg0 : g' ≠ 0 := by
    rw [hg']; rcases min_choice (1 : Γ) (γ / W) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact div_ne_zero hγ w547309
  have w948687 : W * g' ≤ γ := by
    calc W * g' ≤ W * (γ / W) := mul_le_mul_right (min_le_right _ _) _
      _ = γ := by rw [mul_div_cancel₀ _ w547309]
  have w728137 : ∀ x y : F, w x ≤ W → w y < g' → w (x * y) < γ := fun x y hx hy => by
    rw [map_mul]
    exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_left hx _)
      (mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr w547309))) w948687
  have w689457 : ∀ x y : F, w x < g' → w y ≤ W → w (x * y) < γ := fun x y hx hy => by
    rw [mul_comm]; exact w728137 y x hy hx
  have hsub : ∀ x y : F, w x < γ → w y < γ → w (x - y) < γ := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact w.map_add_lt hx (by rwa [w.map_neg])
  have hle : ∀ x : F, w x < g' → w x ≤ W := fun x hx =>
    (hx.le.trans (min_le_left _ _)).trans w537358
  obtain ⟨r1, hr1, e1, f1⟩ := a1 g' hg0
  obtain ⟨r2, w367731, e2, f2⟩ := a2 g' hg0
  have w747348 : w h1 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have w583709 : w h2 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have w462446 : w (D h1) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have w810668 : w (D h2) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  refine ⟨r1 * r2, L.mul_mem hr1 w367731, ?_, ?_⟩
  · have e : h1 * h2 - r1 * r2 = h1 * (h2 - r2) + (h1 - r1) * h2 - (h1 - r1) * (h2 - r2) := by ring
    rw [e]
    exact hsub _ _ (w.map_add_lt (w728137 _ _ w747348 e2) (w689457 _ _ e1 w583709)) (w689457 _ _ e1 (hle _ e2))
  · have e : D (h1 * h2) - D (r1 * r2) = D h1 * (h2 - r2) + h1 * (D h2 - D r2) +
        (D h1 - D r1) * h2 + (h1 - r1) * D h2 - (D h1 - D r1) * (h2 - r2) -
        (h1 - r1) * (D h2 - D r2) := by
      rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine hsub _ _ (hsub _ _ (w.map_add_lt (w.map_add_lt (w.map_add_lt (w728137 _ _ w462446 e2)
      (w728137 _ _ w747348 f2)) (w689457 _ _ f1 w583709)) (w689457 _ _ e1 w810668)) (w689457 _ _ f1 (hle _ e2)))
      (w689457 _ _ e1 (hle _ f2))

theorem w174454 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) (s : F) (d : Γ)
    (hL : ∀ r ∈ L, w (D r * s) ≤ w r * d) {h : F}
    (w877789 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ) :
    w (D h * s) ≤ w h * d := by
  by_cases hD : D h = 0
  · simp [hD]
  by_cases hh : h = 0
  · simp [hh]
  have w291673 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have w669210 : w (D h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hD
  obtain ⟨r, hr, e, f⟩ := w877789 (min (w h) (w (D h))) (by
    rcases min_choice (w h) (w (D h)) with h' | h' <;> rw [h'] <;> assumption)
  have w485201 : w r = w h :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact e.trans_le (min_le_left _ _))
  have fr : w (D r) = w (D h) :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact f.trans_le (min_le_right _ _))
  rw [map_mul, ← fr, ← map_mul, ← w485201]
  exact hL r hr

theorem w628880 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a ρ : PadicAlgCl p} (ha : w668408 c a ρ) {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (D : Derivation (PadicAlgCl p) F F) :
    ∀ g, w (D g * algebraMap _ F ρ) ≤ w g * w (D z) := by
  intro g
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨w922698, hc1, w333658⟩ := w861655 ha hw
  have h0 := hw.1
  have h1 := hw.2.1
  have hη := hw.2.2.2
  set c' := algebraMap (PadicAlgCl p) F c / z with hc'
  set L := IntermediateField.adjoin (PadicAlgCl p) ({z} : Set F) with hL
  have w811480 : z ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have w011777 : c' ∈ L := L.div_mem (L.algebraMap_mem c) w811480
  set lam := max (max (w z) (w c'))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with w605702
  have w313712 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    simpa using w785140 h1 (t := 1) (by simpa using hE.one)
  have w239942 : lam < 1 := max_lt (max_lt w922698 hc1) (max_lt hη w313712)
  have w147078 : w z ≤ lam := le_max_of_le_left (le_max_left _ _)
  have w005232 : w c' ≤ lam := le_max_of_le_left (le_max_right _ _)
  have w670165 : w η ≤ lam := le_max_of_le_right (le_max_left _ _)
  have w499379 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam :=
    le_max_of_le_right (le_max_right _ _)
  have w308160 : lam ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w333658) w147078)
  have w903299 : w875373 lam = 0 := by
    rcases max_choice (max (w z) (w c'))
        (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with h | h <;>
      rw [w605702, h]
    · rcases max_choice (w z) (w c') with h' | h' <;> rw [h'] <;> exact h0 _
    · rcases max_choice (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))) with h' | h' <;>
        rw [h'] <;> exact h0 _
  have hlg : w553964 lam < 0 := w688280 w308160 w903299 w239942
  set M := max (max (w (D z)) (w (D c'))) (w (D η)) with hM
  set Ψ : F → F := fun x => MvPolynomial.aeval ![z, c', x] Φ with hΨ
  have w432456 : Ψ η = η := hE.root.symm
  have w983788 : ∀ x ∈ L, Ψ x ∈ L := by
    intro x hx
    have key : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval ![z, c', x] P ∈ L :=
      fun P => MvPolynomial.induction_on (motive := fun P => MvPolynomial.aeval ![z, c', x] P ∈ L) P
        (fun a => by rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem a)
        (fun P Q hP hQ => by rw [map_add]; exact L.add_mem hP hQ)
        (fun P i hP => by
          rw [map_mul, MvPolynomial.aeval_X]
          refine L.mul_mem hP ?_
          fin_cases i
          · exact w811480
          · exact w011777
          · exact hx)
    exact key Φ
  have w571671 : ∀ N : ℕ, Ψ^[N] 0 ∈ L ∧ w (Ψ^[N] 0) ≤ lam ∧ w (Ψ^[N] 0 - η) ≤ lam ^ (N + 1) ∧
      w (D (Ψ^[N] 0) - D η) ≤ lam ^ N * M := by
    intro N
    induction N with
    | zero =>
      simp only [Function.iterate_zero, id, zero_add, pow_one, pow_zero, one_mul, zero_sub,
        map_zero, Valuation.map_neg]
      exact ⟨L.zero_mem, zero_le, w670165, le_max_right _ _⟩
    | succ N ih =>
      obtain ⟨hxL, hx, he, hf⟩ := ih
      have hC := w375302 w h0 h1 D hE.int w239942.le w499379 w147078 w005232
        (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) hx w670165
        (le_max_right _ _)
      rw [Function.iterate_succ_apply']
      have e1 : w (Ψ (Ψ^[N] 0) - η) ≤ lam ^ (N + 1 + 1) := by
        calc w (Ψ (Ψ^[N] 0) - η) = w (Ψ (Ψ^[N] 0) - Ψ η) := by rw [w432456]
          _ ≤ lam * w (Ψ^[N] 0 - η) := hC.1
          _ ≤ lam * lam ^ (N + 1) := mul_le_mul_right he _
          _ = lam ^ (N + 1 + 1) := by rw [pow_succ' lam (N + 1)]
      refine ⟨w983788 _ hxL, ?_, e1, ?_⟩
      · have e2 : Ψ (Ψ^[N] 0) = η + (Ψ (Ψ^[N] 0) - η) := by ring
        rw [e2]
        exact w.map_add_le w670165 (e1.trans (pow_le_of_le_one zero_le w239942.le (by omega)))
      · calc w (D (Ψ (Ψ^[N] 0)) - D η) = w (D (Ψ (Ψ^[N] 0)) - D (Ψ η)) := by rw [w432456]
          _ ≤ max (lam * w (D (Ψ^[N] 0) - D η)) (w (Ψ^[N] 0 - η) * M) := hC.2
          _ ≤ lam ^ (N + 1) * M := by
            refine max_le ?_ (mul_le_mul_left he _)
            calc lam * w (D (Ψ^[N] 0) - D η) ≤ lam * (lam ^ N * M) := mul_le_mul_right hf _
              _ = lam ^ (N + 1) * M := by rw [pow_succ', mul_assoc]
  have w273629 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (η - r) < γ ∧ w (D η - D r) < γ := by
    intro γ hγ
    obtain ⟨N, hN⟩ := w314278 w308160 hlg (max M 1) hγ
    obtain ⟨hxL, -, he, hf⟩ := w571671 N
    have hb : lam ^ N ≤ lam ^ N * max M 1 := le_mul_of_one_le_right' (le_max_right _ _)
    refine ⟨_, hxL, ?_, ?_⟩
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt
        (he.trans ((pow_le_pow_right_of_le_one' w239942.le (Nat.le_succ N)).trans hb)) hN
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt (hf.trans (mul_le_mul_right (le_max_left _ _) _)) hN
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {h | ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ}
      mul_mem' := fun {a b} ha hb => w512614 w D L ha hb
      one_mem' := fun γ hγ => ⟨1, L.one_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      add_mem' := fun {a b} ha hb γ hγ => by
        obtain ⟨r1, hr1, e1, f1⟩ := ha γ hγ
        obtain ⟨r2, w367731, e2, f2⟩ := hb γ hγ
        refine ⟨r1 + r2, L.add_mem hr1 w367731, ?_, ?_⟩
        · rw [show a + b - (r1 + r2) = (a - r1) + (b - r2) by ring]
          exact w.map_add_lt e1 e2
        · rw [map_add D, map_add D,
            show D a + D b - (D r1 + D r2) = (D a - D r1) + (D b - D r2) by ring]
          exact w.map_add_lt f1 f2
      zero_mem' := fun γ hγ => ⟨0, L.zero_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      algebraMap_mem' := fun t γ hγ => ⟨algebraMap _ F t, L.algebraMap_mem t,
        by simpa using zero_lt_iff.mpr hγ, by simpa using zero_lt_iff.mpr hγ⟩ }
  have w264725 : ∀ h ∈ Algebra.adjoin (PadicAlgCl p) ({z, η} : Set F),
      w (D h * algebraMap _ F ρ) ≤ w h * w (D z) := by
    intro h hh
    have hS : h ∈ S := Algebra.adjoin_le (S := S) (by
      rintro x (rfl | rfl)
      · exact fun γ hγ => ⟨x, w811480, by simpa using zero_lt_iff.mpr hγ,
          by simpa using zero_lt_iff.mpr hγ⟩
      · exact w273629) hh
    exact w174454 w D L _ _ (w247327 hρ hw D) hS
  have hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) ({z, η} : Set F) := by
    rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  exact w748809 D _ _ (w264725 r hr) (w264725 s hs)

def w559306 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) : R[X] :=
  X - MvPolynomial.aeval ![C x, C y, X] Φ


theorem w358918 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h j (Finset.mem_insert_self _ _)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem w503562 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.sum‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Multiset.mem_cons_self _ _)
    · exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem w732403 {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] [CommRing S] [Algebra (PadicAlgCl p) S]
    (f : R →ₐ[PadicAlgCl p] S) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) :
    (w559306 Φ x y).map (f : R →+* S) = w559306 Φ (f x) (f y) := by
  have h := MvPolynomial.comp_aeval_apply (f := ![C x, C y, X]) (Polynomial.mapAlgHom f) Φ
  simp only [w559306, Polynomial.map_sub, Polynomial.map_X]
  congr 1
  rw [← Polynomial.coe_mapAlgHom, h]
  refine congrArg (fun g => MvPolynomial.aeval g Φ) ?_
  funext i
  fin_cases i <;> simp

theorem w059366 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (w350689 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (w110546 : d ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1) : a * b * c * d < 1 := by
  have hab : a * b ≤ 1 := by nlinarith
  have habc : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha hb]
  rcases h with h | h | h | h
  · calc a * b * c * d ≤ a * 1 * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * b * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * 1 * c * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * d := by gcongr
      _ < 1 := by simpa using h

theorem w900860 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (w350689 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (w110546 : d ≤ 1) (he1 : e ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1 ∨ e < 1) : a * b * c * d * e < 1 := by
  rcases h with h | h | h | h | h
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (w059366 ha hb hc hd w350689 hb1 hc1 w110546 (Or.inl h))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (w059366 ha hb hc hd w350689 hb1 hc1 w110546 (Or.inr (Or.inl h)))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (w059366 ha hb hc hd w350689 hb1 hc1 w110546 (Or.inr (Or.inr (Or.inl h))))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (w059366 ha hb hc hd w350689 hb1 hc1 w110546 (Or.inr (Or.inr (Or.inr h))))
  · have h4 : a * b * c * d ≤ 1 := by nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc]
    calc a * b * c * d * e ≤ 1 * e := by gcongr
      _ < 1 := by simpa using h

theorem w111482 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p)
    (m : Fin 3 →₀ ℕ) (c : PadicAlgCl p) :
    MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] (MvPolynomial.monomial m c) =
      C (c * x ^ m 0 * y ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [C_mul, C_pow, mul_assoc]

theorem w618681 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y t : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ht : ‖t‖ < 1) :
    ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).eval t‖ < 1 ∧
      ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).derivative.eval t‖ < 1 := by
  have hΦ := Φ.support_sum_monomial_coeff
  rw [← hΦ, map_sum]
  simp only [w111482, eval_finsetSum, derivative_sum, derivative_C_mul_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx.le
  have w286368 : ∀ n : ℕ, ‖y ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy.le
  have w147913 : ∀ n : ℕ, ‖t ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
  have hxs : ∀ n : ℕ, n ≠ 0 → ‖x ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn
  have w336925 : ∀ n : ℕ, n ≠ 0 → ‖y ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hn
  have w082701 : ∀ n : ℕ, n ≠ 0 → ‖t ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hn
  have hN : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ ≤ 1 := fun n =>
    IsUltrametricDist.norm_natCast_le_one _ n
  have hm0 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 0 → m = 0 := fun m a b c => by
    ext i; fin_cases i <;> simp [a, b, c]
  have hm1 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 1 → m = Finsupp.single 2 1 :=
    fun m a b c => by ext i; fin_cases i <;> simp [a, b, c]
  constructor
  · refine w358918 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul]
    refine w059366 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (hint m) (hxn _) (w286368 _) (w147913 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases w277002 : m 1 = 0
      · by_cases c0 : m 2 = 0
        · left; rw [hm0 m a0 w277002 c0]; exact h0
        · exact Or.inr (Or.inr (Or.inr (w082701 _ c0)))
      · exact Or.inr (Or.inr (Or.inl (w336925 _ w277002)))
    · exact Or.inr (Or.inl (hxs _ a0))
  · refine w358918 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    refine w900860 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hint m) (hxn _) (w286368 _) (hN _) (w147913 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases w277002 : m 1 = 0
      · by_cases c0 : m 2 = 0
        · right; right; right; left; simp [c0]
        · by_cases c1 : m 2 = 1
          · left; rw [hm1 m a0 w277002 c1]; exact h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (w082701 _ (by omega)))))
      · exact Or.inr (Or.inr (Or.inl (w336925 _ w277002)))
    · exact Or.inr (Or.inl (hxs _ a0))

theorem w941707 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (w559306 Φ x y).eval t = 0 ∧
      (w559306 Φ x y).derivative.eval t ≠ 0 := by
  set Ψ := MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ with hΨ
  have hg : w559306 Φ x y = X - Ψ := rfl
  have w197245 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → (w559306 Φ x y).derivative.eval t ≠ 0 := by
    intro t ht h
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one, sub_eq_zero] at h
    have := (w618681 hint h0 h1 hx hy ht).2
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  suffices ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (w559306 Φ x y).eval t = 0 from
    let ⟨t, ht, h⟩ := this; ⟨t, ht, h, w197245 t ht⟩
  have hz := w618681 hint h0 h1 hx hy (t := 0) (by simp)
  by_cases hg0 : (w559306 Φ x y).eval 0 = 0
  · exact ⟨0, by simp, hg0⟩
  by_contra hno
  push Not at hno
  have hs := (IsAlgClosed.splits (w559306 Φ x y)).eval_derivative_eq_eval_mul_sum hg0
  have hsum : ‖((w559306 Φ x y).roots.map fun r => 1 / (0 - r)).sum‖ ≤ 1 := by
    refine w503562 _ fun w hw => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    have hr1 : 1 ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      exact hno r hlt (Polynomial.mem_roots'.mp hr).2
    rw [norm_div, norm_one, zero_sub, norm_neg]
    exact div_le_one_of_le₀ hr1 (norm_nonneg _)
  have w107972 : ‖(w559306 Φ x y).eval 0‖ < 1 := by
    rw [hg, eval_sub, eval_X, zero_sub, norm_neg]; exact hz.1
  have hd : ‖(w559306 Φ x y).derivative.eval 0‖ < 1 := by
    rw [hs, norm_mul]
    calc _ ≤ ‖(w559306 Φ x y).eval 0‖ * 1 := by gcongr
      _ < 1 := by simpa using w107972
  have w860464 : (1 : PadicAlgCl p) = (w559306 Φ x y).derivative.eval 0 +
      Ψ.derivative.eval 0 := by
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one]; ring
  have := IsUltrametricDist.norm_add_le_max ((w559306 Φ x y).derivative.eval 0)
    (Ψ.derivative.eval 0)
  rw [← w860464, norm_one] at this
  exact absurd this (not_le.mpr (max_lt hd hz.2))



def w214580 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K) :
    ℕ → PowerSeries K
  | 0 => 0
  | n + 1 => w214580 G x e n - e * G.eval (x + w214580 G x e n)

theorem w141699 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e y : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (hy : PowerSeries.X ∣ y) (n : ℕ)
    (hq : PowerSeries.X ^ (n + 1) ∣ G.eval (x + y)) :
    PowerSeries.X ^ (n + 2) ∣ G.eval (x + (y - e * G.eval (x + y))) := by
  obtain ⟨k, hk⟩ := binomExpansion G (x + y) (-(e * G.eval (x + y)))
  have h1 : x + (y - e * G.eval (x + y)) = x + y + -(e * G.eval (x + y)) := by ring
  rw [h1, hk]
  have h2 : G.eval (x + y) + G.derivative.eval (x + y) * -(e * G.eval (x + y)) +
      k * (-(e * G.eval (x + y))) ^ 2 =
      e * (G.eval (x + y) * (G.derivative.eval x - G.derivative.eval (x + y))) +
      k * (-(e * G.eval (x + y))) ^ 2 := by
    linear_combination (-(G.eval (x + y))) * he
  rw [h2]
  have hd : PowerSeries.X ∣ G.derivative.eval x - G.derivative.eval (x + y) := by
    refine dvd_trans ?_ (sub_dvd_eval_sub x (x + y) G.derivative)
    have : x - (x + y) = -y := by ring
    rw [this]
    exact (dvd_neg).mpr hy
  refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
  · rw [pow_succ]
    exact mul_dvd_mul hq hd
  · have h3 : PowerSeries.X ^ (n + 1) ∣ -(e * G.eval (x + y)) :=
      (dvd_neg).mpr (dvd_mul_of_dvd_right hq _)
    have h4 := pow_dvd_pow_of_dvd h3 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by omega)) h4

theorem w663246 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x) (n : ℕ) :
    PowerSeries.X ∣ w214580 G x e n ∧
      PowerSeries.X ^ (n + 1) ∣ G.eval (x + w214580 G x e n) := by
  induction n with
  | zero => simpa [w214580] using h0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [w214580]
      refine dvd_sub ih.1 (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) ih.2) _)
    · simp only [w214580]
      exact w141699 G x e _ he ih.1 n ih.2

theorem w711687 {K : Type} [Field K] (G : (PowerSeries K)[X])
    (x e : PowerSeries K) (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x)
    (i j : ℕ) (hij : i ≤ j) :
    PowerSeries.X ^ (i + 1) ∣ w214580 G x e j - w214580 G x e i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 : w214580 G x e (j + 1) - w214580 G x e i =
        -(e * G.eval (x + w214580 G x e j)) +
        (w214580 G x e j - w214580 G x e i) := by
      simp only [w214580]; ring
    rw [h1]
    refine dvd_add ((dvd_neg).mpr (dvd_mul_of_dvd_right ?_ _)) ih
    exact dvd_trans (pow_dvd_pow _ (by omega)) (w663246 G x e he h0 j).2

theorem w582996 {K : Type} [Field K] (φ : PowerSeries K)
    (h : ∀ n, PowerSeries.X ^ n ∣ φ) : φ = 0 := by
  ext m
  have := PowerSeries.X_pow_dvd_iff.mp (h (m + 1)) m (by omega)
  simpa using this

theorem w304717 {K : Type} [Field K] {G : (PowerSeries K)[X]} {t : K}
    (h0 : (G.map PowerSeries.constantCoeff).eval t = 0)
    (h1 : (G.map PowerSeries.constantCoeff).derivative.eval t ≠ 0) :
    ∃ s : PowerSeries K, PowerSeries.constantCoeff s = t ∧ G.eval s = 0 := by
  have w000881 : ∀ (H : (PowerSeries K)[X]) (y : PowerSeries K),
      PowerSeries.constantCoeff (H.eval y) = (H.map PowerSeries.constantCoeff).eval
        (PowerSeries.constantCoeff y) := by
    intro H y
    rw [eval_map, eval₂_at_apply]
  set x : PowerSeries K := PowerSeries.C t with hx
  have hxc : PowerSeries.constantCoeff x = t := by simp [hx]
  set d := G.derivative.eval x with hd
  have hdc : PowerSeries.constantCoeff d ≠ 0 := by
    rw [hd, w000881, hxc, ← derivative_map]
    exact h1
  have he : d⁻¹ * G.derivative.eval x = 1 := PowerSeries.inv_mul_cancel d hdc
  have w736210 : PowerSeries.X ∣ G.eval x := by
    rw [PowerSeries.X_dvd_iff, w000881, hxc]
    exact h0
  set Y := w214580 G x d⁻¹ with hY
  let s' : PowerSeries K := PowerSeries.mk fun m => PowerSeries.coeff m (Y (m + 1))
  have hs' : ∀ n, PowerSeries.X ^ n ∣ s' - Y n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hc := w711687 G x d⁻¹ he w736210 (m + 1) n (by omega)
    rw [PowerSeries.X_pow_dvd_iff] at hc
    have := hc m (by omega)
    simp only [map_sub, s', PowerSeries.coeff_mk] at this ⊢
    rw [← hY] at this
    linear_combination -this
  have w782775 : PowerSeries.constantCoeff s' = 0 := by
    have h := (w663246 G x d⁻¹ he w736210 1).1
    rw [PowerSeries.X_dvd_iff] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h
  refine ⟨x + s', by rw [map_add, hxc, w782775, add_zero], ?_⟩
  apply w582996
  intro n
  have h2 : G.eval (x + s') = (G.eval (x + s') - G.eval (x + Y n)) + G.eval (x + Y n) := by ring
  rw [h2]
  refine dvd_add (dvd_trans ?_ (sub_dvd_eval_sub _ _ G)) ?_
  · have : x + s' - (x + Y n) = s' - Y n := by ring
    rw [this]
    exact hs' n
  · exact dvd_trans (pow_dvd_pow _ (by omega)) (w663246 G x d⁻¹ he w736210 n).2


theorem w896595 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y w : R) :
    (MvPolynomial.aeval ![C x, C y, X] Φ).eval w = MvPolynomial.aeval ![x, y, w] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C k => simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp

theorem w292042 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {L : Type} [Field L] [Algebra (PadicAlgCl p) L] {x s : L}
    (hx : Transcendental (PadicAlgCl p) x)
    (w713276 : w559306 Φ x (algebraMap (PadicAlgCl p) L c / x) ≠ 0)
    (hs : (w559306 Φ x (algebraMap (PadicAlgCl p) L c / x)).eval s = 0) :
    ∃ σ : F →ₐ[PadicAlgCl p] L, σ z = x ∧ σ η = s := by
  let E := (PadicAlgCl p)⟮z⟯
  let ψ : E →ₐ[PadicAlgCl p] L := (((PadicAlgCl p)⟮x⟯.val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom).comp
    (RatFunc.algEquivOfTranscendental z hE.free).symm.toAlgHom)
  let w111714 : E := AdjoinSimple.gen _ z
  have hψ : ψ w111714 = x := by
    show ((RatFunc.algEquivOfTranscendental x hx)
      ((RatFunc.algEquivOfTranscendental z hE.free).symm (AdjoinSimple.gen _ z)) : L) = x
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  let w864189 : E[X] := w559306 Φ w111714 (algebraMap _ E c / w111714)
  have hF : w864189.map (algebraMap E F) = w559306 Φ z (algebraMap _ F c / z) := by
    have h := w732403 E.val Φ w111714 (algebraMap _ E c / w111714)
    refine h.trans ?_
    simp [w111714, map_div₀]
  have hL : w864189.map (ψ : E →+* L) = w559306 Φ x (algebraMap _ L c / x) := by
    rw [w732403]
    simp [map_div₀, hψ]
  have w149738 : w864189 ≠ 0 := by
    intro h; apply w713276; rw [← hL, h, Polynomial.map_zero]
  have w432456 : aeval η w864189 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hF, w559306, eval_sub, eval_X,
      w896595, ← hE.root, sub_self]
  have hint : IsIntegral E η := (isAlgebraic_iff_isIntegral).mp ⟨w864189, w149738, w432456⟩
  have htop : E⟮η⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := PadicAlgCl p),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact hE.gen
  have w795580 : (minpoly E η).natDegree = w864189.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', ← hE.least,
      ← Polynomial.natDegree_map (f := algebraMap E F) (p := w864189), hF]
    rfl
  obtain ⟨q, hq⟩ := minpoly.dvd E η w432456
  have hm0 : minpoly E η ≠ 0 := minpoly.ne_zero hint
  have w190203 : q ≠ 0 := by rintro rfl; exact w149738 (by rw [hq, mul_zero])
  have w146431 : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hm0 w190203] at this
    omega
  let _ : Algebra E L := ψ.toRingHom.toAlgebra
  have hmem : s ∈ (minpoly E η).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨hm0, ?_⟩
    have h1 := hs
    rw [← hL, hq, Polynomial.eq_C_of_natDegree_eq_zero w146431, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C] at h1
    have hk : (ψ : E →+* L) (q.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h0; apply w190203
      rw [Polynomial.eq_C_of_natDegree_eq_zero w146431, h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp h1).resolve_right hk
  let σ' : E⟮η⟯ →ₐ[E] L := (algHomAdjoinIntegralEquiv E hint).symm ⟨s, hmem⟩
  let w216729 : F →ₐ[E] L := σ'.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom)
  have w454221 : ∀ g : E, w216729 (algebraMap E F g) = ψ g := fun g => w216729.commutes g
  refine ⟨{ w216729.toRingHom with commutes' := fun k => ?_ }, ?_, ?_⟩
  · change w216729 (algebraMap _ F k) = _
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) E F, w454221]
    exact ψ.commutes k
  · change w216729 z = x
    rw [← hψ, ← w454221]
    rfl
  · change w216729 η = s
    have : ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
        (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom) η =
      AdjoinSimple.gen E η := rfl
    simp only [w216729, AlgHom.comp_apply] at this ⊢
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen E hint ⟨s, hmem⟩



def w857156 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem w072300 (n : Multiplicative ℤ) :
    w857156 n = Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n)) := rfl

theorem w672889 : StrictMono w857156 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) <
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

def w247586 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' w857156

theorem w116608 : Monotone w247586 :=
  WithZero.map'_mono w672889.monotone

theorem w453073 : StrictMono w247586 :=
  WithZero.map'_strictMono w672889

theorem w367812 (x : WithZero (Multiplicative ℤ)) : w553964 (w247586 x) = 0 := by
  induction x using WithZero.expRecOn with
  | zero => simp [w553964]
  | exp n =>
    simp [w553964, w247586, WithZero.exp, w072300]

theorem w477714 (n : ℤ) : w875373 (w247586 (WithZero.exp n)) = -n := by
  simp [w875373, w247586, WithZero.exp, w072300]

theorem w986491 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (σ : F →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p))
    (hz : σ z = algebraMap _ _ a +
      ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)))
    (s : PowerSeries (PadicAlgCl p)) (hs : PowerSeries.constantCoeff s = t)
    (hη : σ η = (s : LaurentSeries (PadicAlgCl p))) :
    ∃ u : Valuation F Γ, w240037 z η a u := by
  let v : Valuation (LaurentSeries (PadicAlgCl p)) (WithZero (Multiplicative ℤ)) := Valued.v
  let u : Valuation F Γ := (v.map w247586 w116608).comap (σ : F →+* _)
  have hu : ∀ g, u g = w247586 (v (σ g)) := fun g => rfl
  have hconst : ∀ c : PadicAlgCl p,
      algebraMap (PadicAlgCl p) (LaurentSeries (PadicAlgCl p)) c =
        ((PowerSeries.C c : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) := by
    intro c
    rfl
  have w399561 : ∀ f : PowerSeries (PadicAlgCl p), v (f : LaurentSeries (PadicAlgCl p)) ≤ 1 := by
    intro f
    have := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero (PadicAlgCl p) (d := 0) f).mpr
      (fun n hn => absurd hn (Nat.not_lt_zero n))
    simpa using this
  refine ⟨u, ⟨⟨fun g => ?_, fun c => ?_⟩, ?_, t, ht, ?_⟩⟩
  · rw [hu]; exact w367812 _
  · rw [hu, AlgHom.commutes]
    by_cases hc : c = 0
    · subst hc; simp [w875373]
    · have h1 : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) = 1 := by
        have ha := w399561 (PowerSeries.C c)
        have hb := w399561 (PowerSeries.C c⁻¹)
        rw [← hconst] at ha hb
        have hm : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) *
            v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        exact le_antisymm ha (by
          by_contra hlt'
          have hlt := not_le.mp hlt'
          have := mul_lt_one_of_lt_of_le hlt hb
          rw [hm] at this
          exact lt_irrefl _ this)
      rw [h1, ← WithZero.exp_zero, w477714]
      simp
  · rw [hu, map_sub, hz, AlgHom.commutes, add_sub_cancel_left]
    have : v ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) =
        WithZero.exp (-1) := by
      simpa using LaurentSeries.valuation_X_pow (PadicAlgCl p) 1
    rw [this, w477714]
    simp
  · rw [hu, map_sub, hη, AlgHom.commutes, hconst, ← map_sub]
    have w573381 : v (((s - PowerSeries.C t : PowerSeries (PadicAlgCl p)) :
        LaurentSeries (PadicAlgCl p))) ≤ WithZero.exp (-(1 : ℕ) : ℤ) := by
      rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      obtain rfl : n = 0 := by omega
      simp [hs]
    calc w247586 (v _) ≤ w247586 (WithZero.exp (-(1 : ℕ) : ℤ)) :=
          w116608 w573381
      _ < w247586 1 := w453073 (by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
      _ = 1 := map_one _


theorem w341870 {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) :
    Transcendental (PadicAlgCl p)
      (((PowerSeries.C a + PowerSeries.X : PowerSeries (PadicAlgCl p))) :
        LaurentSeries (PadicAlgCl p)) := by
  rw [transcendental_iff_injective]
  let φ : (PadicAlgCl p)[X] →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    ({ HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl } :
      PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p)).comp
      (Polynomial.coeToPowerSeries.algHom (PadicAlgCl p))
  have key : ∀ P : (PadicAlgCl p)[X], aeval (((PowerSeries.C a + PowerSeries.X :
      PowerSeries (PadicAlgCl p))) : LaurentSeries (PadicAlgCl p)) P = φ (P.comp (X + C a)) := by
    intro P
    rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [φ, add_comm]
  intro P Q h
  rw [key, key] at h
  have h2 : P.comp (X + C a) = Q.comp (X + C a) :=
    Polynomial.coe_injective (PadicAlgCl p) (HahnSeries.ofPowerSeries_injective h)
  have h3 := congrArg (fun R : (PadicAlgCl p)[X] => R.comp (X - C a)) h2
  simpa [Polynomial.comp_assoc] using h3

theorem w466291 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a : PadicAlgCl p} (ha : w231743 c a) : ∃ u : Valuation F Γ, w240037 z η a u := by
  obtain ⟨w350689, hca⟩ := ha
  have hy : ‖c / a‖ < 1 := by
    rcases hca with rfl | hlt
    · simp
    · have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) hlt
      rw [norm_div, div_lt_one ha0]
      exact hlt
  obtain ⟨t, ht, hgt, hdt⟩ := w941707 hE.int hE.zero hE.one w350689 hy
  let A : PowerSeries (PadicAlgCl p) := PowerSeries.C a + PowerSeries.X
  let B : PowerSeries (PadicAlgCl p) := PowerSeries.C c * A⁻¹
  let G := w559306 Φ A B
  have w671926 : PowerSeries.constantCoeff A = a := by simp [A]
  let κ : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] PadicAlgCl p :=
    { PowerSeries.constantCoeff with commutes' := fun k => by simp }
  have hG : G.map PowerSeries.constantCoeff = w559306 Φ a (c / a) := by
    refine (w732403 κ Φ A B).trans ?_
    congr 1
    change PowerSeries.constantCoeff (PowerSeries.C c * A⁻¹) = c / a
    rw [map_mul, PowerSeries.constantCoeff_inv, w671926, PowerSeries.constantCoeff_C, div_eq_mul_inv]
  obtain ⟨s, hs0, hsG⟩ := w304717 (G := G) (t := t) (by rw [hG]; exact hgt)
    (by rw [hG]; exact hdt)
  let ι' : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    { HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl }
  have w482950 : ι' B = algebraMap _ _ c / ι' A := by
    rcases hca with rfl | hlt
    · simp [B]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg c))
      have w732227 : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [w671926]; exact ha0)
      have w479516 : ι' A ≠ 0 := by
        intro h0
        have h1 := congrArg ι' w732227
        rw [map_mul, h0, zero_mul, map_one] at h1
        exact zero_ne_one h1
      rw [eq_div_iff w479516, show B = PowerSeries.C c * A⁻¹ from rfl, map_mul, mul_assoc, ← map_mul,
        mul_comm A⁻¹, w732227, map_one, mul_one]
      rfl
  have w932139 : G.map (ι' : PowerSeries (PadicAlgCl p) →+* _) =
      w559306 Φ (ι' A) (algebraMap _ _ c / ι' A) := by
    rw [w732403, w482950]
  have hsL : (w559306 Φ (ι' A) (algebraMap _ _ c / ι' A)).eval (ι' s) = 0 := by
    rw [← w932139, Polynomial.eval_map]
    change Polynomial.eval₂ (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p))
      ((ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) s) G = 0
    rw [Polynomial.eval₂_at_apply, hsG, map_zero]
  have w713276 : w559306 Φ (ι' A) (algebraMap _ _ c / ι' A) ≠ 0 := by
    rw [← w932139]
    intro h0
    apply hdt
    have hinj : Function.Injective
        (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) :=
      HahnSeries.ofPowerSeries_injective
    have w736210 : G = 0 := Polynomial.map_injective _ hinj (by rw [h0, Polynomial.map_zero])
    rw [← hG, w736210]
    simp
  obtain ⟨σ, w401600, w079547⟩ := w292042 hE (w341870 a) w713276 hsL
  refine w986491 ht σ ?_ s hs0 w079547
  rw [w401600]
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C a + PowerSeries.X) = _
  rw [map_add]
  rfl

theorem w032742 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, dif_neg h0, WithZero.unzero_coe] at hl ho
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  have : Multiplicative.toAdd g = toLex (0, 0) := by
    rw [← toLex_ofLex (Multiplicative.toAdd g)]; congr 1; ext <;> simp [hl, h2]
  have : g = 1 := by
    rw [← ofAdd_toAdd g, this]; rfl
  rw [this]; rfl

theorem w467338 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, dif_neg h0, WithZero.unzero_coe] at hl ⊢
  congr 1
  rw [← ofAdd_toAdd g]
  congr 1
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  simp [← hl]

theorem w653591 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem w666245 (a : ℤ) (N : ℕ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ^ N =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), N * a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction N with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, ← WithZero.coe_mul, ← ofAdd_add]
    congr 2
    push_cast
    rw [add_mul, one_mul, ← toLex_add, Prod.mk_add_mk, add_zero]

theorem w801062 {γ : Γ} (hl : w553964 γ = 0) (ho : w875373 γ = 1) : γ < 1 := by
  have h0 : γ ≠ 0 := by rintro rfl; simp [w875373] at ho
  rw [w467338 h0 hl, ho]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, w653591]
  norm_num

theorem w386623 {γ δ : Γ} (hγ : w553964 γ = 0) (hδ : w553964 δ = 0) (w522544 : δ ≠ 0) (h1 : γ < 1) :
    ∃ N : ℕ, γ ^ N < δ := by
  by_cases w528902 : γ = 0
  · exact ⟨1, by rw [w528902, pow_one]; exact zero_lt_iff.mpr w522544⟩
  rw [w467338 w528902 hγ] at h1 ⊢
  rw [w467338 w522544 hδ]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, w653591] at h1
  refine ⟨(w875373 δ).natAbs + 1, ?_⟩
  rw [w666245, w653591]
  push_cast
  have hk : 1 ≤ w875373 γ := by omega
  have h3 := abs_nonneg (w875373 δ)
  have h4 := le_abs_self (w875373 δ)
  nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (sub_nonneg.mpr hk)]

theorem w442246 {σ R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : σ → L) (hX : ∀ i, v (X i) ≤ 1)
    (hY : ∀ i, v (Y i) ≤ 1) (ε : Γ₀) (h : ∀ i, v (X i - Y i) ≤ ε) (P : MvPolynomial σ R) :
    v (MvPolynomial.aeval X P) ≤ 1 ∧ v (MvPolynomial.aeval Y P) ≤ 1 ∧
      v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C s => simp only [MvPolynomial.aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 (hX i)
    · simpa using mul_le_mul' hP.2.1 (hY i)
    · have e : MvPolynomial.aeval X P * X i - MvPolynomial.aeval Y P * Y i =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) * X i +
            MvPolynomial.aeval Y P * (X i - Y i) := by ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' hP.2.2 (hX i)
      · simpa using mul_le_mul' hP.2.1 (h i)

theorem w591355 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : R[X]) : v (aeval x P) ≤ 1 ∧ v (aeval y P) ≤ 1 ∧ v (aeval x P - aeval y P) ≤ v (x - y) := by
  induction P using Polynomial.induction_on with
  | C s => simp only [aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | monomial n s hP =>
    have e : ∀ u : L, aeval u (C s * X ^ (n + 1)) = aeval u (C s * X ^ n) * u := by
      intro u; simp [pow_succ, mul_assoc]
    rw [e x, e y]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 hx
    · simpa using mul_le_mul' hP.2.1 hy
    · have e2 : aeval x (C s * X ^ n) * x - aeval y (C s * X ^ n) * y =
          (aeval x (C s * X ^ n) - aeval y (C s * X ^ n)) * x +
            aeval y (C s * X ^ n) * (x - y) := by
        ring
      rw [e2]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' hP.2.2 hx).trans (by rw [mul_one])
      · exact (mul_le_mul' hP.2.1 le_rfl).trans (by rw [one_mul])

theorem w889619 {σ R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (Z : σ → R)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => algebraMap R L (Z i)) P =
      algebraMap R L (MvPolynomial.eval Z P) := by
  have := MvPolynomial.aeval_algebraMap_apply L Z P
  simpa [Function.comp_def, MvPolynomial.coe_aeval_eq_eval] using this

theorem w170726 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : Fin 3 → L) (Z : Fin 3 → R)
    (hX : ∀ i, v (X i) ≤ 1) (hY : ∀ i, v (Y i) ≤ 1) (hXY : ∀ i, i ≠ 2 → X i = Y i) (ε : Γ₀)
    (hXZ : ∀ i, v (X i - algebraMap R L (Z i)) ≤ ε) (w079372 : ∀ i, v (Y i - algebraMap R L (Z i)) ≤ ε)
    (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
      (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) ≤
      v (X 2 - Y 2) * ε := by
  have w512847 : ∀ i, v (algebraMap R L (Z i)) ≤ 1 := fun i => hR _
  induction P using MvPolynomial.induction_on with
  | C s => simp
  | add P Q hP hQ =>
    have e : MvPolynomial.aeval X (P + Q) - MvPolynomial.aeval Y (P + Q) -
        (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P + Q))) =
        (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) +
        (MvPolynomial.aeval X Q - MvPolynomial.aeval Y Q -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 Q))) := by
      simp only [map_add]; ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j hP =>
    have w768970 := (w442246 v hR Y (fun i => algebraMap R L (Z i)) hY w512847 ε w079372 P).2.2
    rw [w889619] at w768970
    have hp' := hR (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))
    rcases eq_or_ne j 2 with rfl | hj
    · have e : MvPolynomial.aeval X (P * MvPolynomial.X 2) -
          MvPolynomial.aeval Y (P * MvPolynomial.X 2) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X 2 +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X 2 - algebraMap R L (Z 2)) +
          (X 2 - Y 2) * (MvPolynomial.aeval Y P - algebraMap R L (MvPolynomial.eval Z P)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_one]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_) <;>
        simp only [map_mul]
      · exact (mul_le_mul' hP (hX 2)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ 2)).trans (by rw [mul_one])
      · exact mul_le_mul' le_rfl w768970
    · have w404303 := hXY j hj
      have e : MvPolynomial.aeval X (P * MvPolynomial.X j) -
          MvPolynomial.aeval Y (P * MvPolynomial.X j) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X j))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X j +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X j - algebraMap R L (Z j)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_zero, mul_zero, zero_add]
        rw [← w404303]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> simp only [map_mul]
      · exact (mul_le_mul' hP (hX j)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ j)).trans (by rw [mul_one])

theorem w606355 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X : Fin 3 → L) (ε : Γ₀) (hε : ε ≤ 1)
    (hX : ∀ i, v (X i) ≤ ε) (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) -
      algebraMap R L (P.coeff (Finsupp.single 2 1))) ≤ ε := by
  have hX1 : ∀ i, v (X i) ≤ 1 := fun i => (hX i).trans hε
  induction P using MvPolynomial.induction_on with
  | C s =>
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add P Q hP hQ =>
    simp only [map_add, MvPolynomial.coeff_add]
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j _ =>
    have hd := (w442246 v hR X X hX1 hX1 1 (fun _ => by simp) (MvPolynomial.pderiv 2 P)).1
    rw [MvPolynomial.coeff_mul_X']
    rcases eq_or_ne j 2 with rfl | hj
    · have h0 := (w442246 v hR X 0 hX1 (fun _ => by simp) ε
        (fun i => by simpa using hX i) P).2.2
      rw [MvPolynomial.aeval_zero] at h0
      have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2)) -
          algebraMap R L (if (2 : Fin 3) ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single 2 1) else 0) =
          (MvPolynomial.aeval X P - algebraMap R L (MvPolynomial.constantCoeff P)) +
            X 2 * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.constantCoeff_eq]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le h0 ?_)
      rw [map_mul]
      exact (mul_le_mul' (hX 2) hd).trans (by rw [mul_one])
    · have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X j)) -
          algebraMap R L (if j ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single j 1) else 0) =
            X j * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        have : j ∉ (Finsupp.single (2 : Fin 3) 1).support := by
          simp [Finsupp.mem_support_iff, Finsupp.single_apply, Ne.symm hj, hj]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, this, hj]
      rw [e, map_mul]
      exact (mul_le_mul' (hX j) hd).trans (by rw [mul_one])

theorem w326496 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (Φ : MvPolynomial (Fin 3) K) (z w η : F) (a b t : K) (hz : v z ≤ 1) (hw : v w ≤ 1)
    (hwb : v (w - algebraMap K F b) ≤ v (z - algebraMap K F a))
    (hε : v (z - algebraMap K F a) < 1)
    (hη : η = MvPolynomial.aeval ![z, w, η] Φ) (ht : t = MvPolynomial.eval ![a, b, t] Φ)
    (hd : 1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) ≠ 0)
    (w430726 : v (η - algebraMap K F t) < 1) (x : ℕ → F) (hx0 : x 0 = algebraMap K F t)
    (hxs : ∀ k, x (k + 1) = x k - (x k - MvPolynomial.aeval ![z, w, x k] Φ) /
      algebraMap K F (1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) :
    ∀ N : ℕ, v (η - x N) ≤ v (z - algebraMap K F a) ^ (N + 1) := by
  obtain ⟨ε, w262948⟩ : ∃ ε, ε = v (z - algebraMap K F a) := ⟨_, rfl⟩
  rw [← w262948] at hwb hε ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) := ⟨_, rfl⟩
  rw [← hq] at hd hxs
  have hD : v (algebraMap K F (1 - q)) = 1 := hK1 _ hd
  have hD0 : algebraMap K F (1 - q) ≠ 0 := by
    intro h; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hD' : algebraMap K F (1 - q) = 1 - algebraMap K F q := by rw [map_sub, map_one]
  have w027006 : v η ≤ 1 := by
    have : η = (η - algebraMap K F t) + algebraMap K F t := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le w430726.le (hK t))
  have w062821 := congrArg (algebraMap K F) ht
  have w586911 : v (η - algebraMap K F t) ≤ ε := by
    obtain ⟨e, he⟩ : ∃ e, e = v (η - algebraMap K F t) := ⟨_, rfl⟩
    rw [← he] at w430726 ⊢
    have w316566 : max ε e < 1 := max_lt hε w430726
    have h3 := w170726 v hK ![z, w, η] ![z, w, algebraMap K F t] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, w027006])
      (by intro i; fin_cases i <;> simp [hz, hw, hK])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) (max ε e)
      (by intro i; fin_cases i <;> simp [← w262948, ← he, hwb.trans (le_max_left _ _)])
      (by intro i; fin_cases i <;> simp [← w262948, hwb.trans (le_max_left _ _)]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
      (η - algebraMap K F t) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤
        v (η - algebraMap K F t) * max ε e at h3
    rw [← hq, ← he] at h3
    have hl := (w442246 v hK ![z, w, algebraMap K F t]
      (fun i => algebraMap K F (![a, b, t] i))
      (by intro i; fin_cases i <;> simp [hz, hw, hK]) (fun i => hK _) ε
      (by intro i; fin_cases i <;> simp [← w262948, hwb]) Φ).2.2
    rw [w889619] at hl
    have key : (η - algebraMap K F t) * algebraMap K F (1 - q) =
        (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          (η - algebraMap K F t) * algebraMap K F q) +
        (MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          algebraMap K F (MvPolynomial.eval ![a, b, t] Φ)) := by
      rw [hD']; linear_combination hη - w062821
    have hb : e ≤ max (e * max ε e) ε := by
      have := congrArg v key
      rw [map_mul, hD, mul_one] at this
      rw [← he] at this
      exact this.le.trans ((v.map_add _ _).trans (max_le_max h3 hl))
    by_contra w713276
    push_neg at w713276
    have hpos : 0 < e := lt_of_le_of_lt zero_le' w713276
    rcases le_max_iff.mp hb with h | h
    · exact absurd h (not_le.mpr (mul_lt_of_lt_one_right hpos w316566))
    · exact absurd h (not_le.mpr w713276)
  intro N
  induction N with
  | zero => rw [hx0, zero_add, pow_one]; exact w586911
  | succ k ih =>
    have w951981 : ε ^ (k + 1) ≤ ε := pow_le_of_le_one zero_le' hε.le (Nat.succ_ne_zero k)
    have hxk : v (x k - algebraMap K F t) ≤ ε := by
      have : x k - algebraMap K F t = -(η - x k) + (η - algebraMap K F t) := by ring
      rw [this]
      exact (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact ih.trans w951981) w586911)
    have w358131 : v (x k) ≤ 1 := by
      have : x k = (x k - algebraMap K F t) + algebraMap K F t := by ring
      rw [this]; exact (v.map_add _ _).trans (max_le (hxk.trans hε.le) (hK t))
    have h3 := w170726 v hK ![z, w, η] ![z, w, x k] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, w027006])
      (by intro i; fin_cases i <;> simp [hz, hw, w358131])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) ε
      (by intro i; fin_cases i <;> simp [← w262948, hwb, w586911])
      (by intro i; fin_cases i <;> simp [← w262948, hwb, hxk]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
      (η - x k) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤ v (η - x k) * ε at h3
    rw [← hq] at h3
    have e1 : (x k - MvPolynomial.aeval ![z, w, x k] Φ) / algebraMap K F (1 - q) *
        algebraMap K F (1 - q) = x k - MvPolynomial.aeval ![z, w, x k] Φ := div_mul_cancel₀ _ hD0
    have key : (η - x (k + 1)) * algebraMap K F (1 - q) =
        MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
          (η - x k) * algebraMap K F q := by
      rw [hxs k]
      linear_combination e1 + (η - x k) * hD' + hη
    have := congrArg v key
    rw [map_mul, hD, mul_one] at this
    rw [this, pow_succ]
    exact h3.trans (mul_le_mul' ih le_rfl)

theorem w859589 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) :
    ((NormedField.valuation x : NNReal) : ℝ) = ‖x‖ := by
  rw [NormedField.valuation_apply, coe_nnnorm]

theorem w516273 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) :
    ∃ Ψ : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      MvPolynomial.map (algebraMap _ (PadicAlgCl p)) Ψ = Φ := by
  have : Φ ∈ Set.range (MvPolynomial.map (algebraMap
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro s hs
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hs
    refine ⟨⟨Φ.coeff m, ?_⟩, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, w859589, NNReal.coe_one]
    exact hint m
  exact this

theorem w258939 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (w313712 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    ‖MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  have w891295 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, w859589, NNReal.coe_one]; exact hx
  obtain ⟨Ψ, rfl⟩ := w516273 Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  set ε := max (NormedField.valuation a) (max (NormedField.valuation b) (NormedField.valuation t))
  have hε : ε < 1 := max_lt (w891295 a ha) (max_lt (w891295 b hb) (w891295 t ht))
  have h := w606355 NormedField.valuation hR ![a, b, t] ε hε.le
    (by intro i; fin_cases i <;> simp [ε]) Ψ
  rw [MvPolynomial.coeff_map] at w313712
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have hc := w891295 _ w313712
  have : NormedField.valuation (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ)) < 1 := by
    have e : MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) =
        (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) -
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1))) +
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h.trans_lt hε) hc)
  rw [← NNReal.coe_lt_coe, w859589, NNReal.coe_one] at this
  exact this

theorem w835412 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (w313712 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t t' : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1)
    (h : t = MvPolynomial.eval ![a, b, t] Φ) (h' : t' = MvPolynomial.eval ![a, b, t'] Φ) :
    t = t' := by
  have w891295 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, w859589, NNReal.coe_one]; exact hx
  have hq := w891295 _ (w258939 Φ hint w313712 ha hb ht')
  obtain ⟨Ψ, rfl⟩ := w516273 Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  have mem : ∀ x : PadicAlgCl p, ‖x‖ < 1 →
      x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := fun x hx =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (w891295 x hx).le
  have ev : ∀ (X : Fin 3 → PadicAlgCl p)
      (P : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring),
      MvPolynomial.eval X (MvPolynomial.map
      (algebraMap (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p)) P) =
      MvPolynomial.aeval X P := fun X P => by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [ev] at h h'
  rw [MvPolynomial.pderiv_map, ev] at hq
  let Z : Fin 3 → (NormedField.valuation (K := PadicAlgCl p)).valuationSubring :=
    ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩, ⟨t', mem t' ht'⟩]
  have w512847 : (fun i => algebraMap _ (PadicAlgCl p) (Z i)) = ![a, b, t'] := by
    funext i; fin_cases i <;> rfl
  have w222497 : ∀ i, algebraMap _ (PadicAlgCl p) (Z i) = ![a, b, t'] i := fun i => congrFun w512847 i
  have hX : ∀ i, NormedField.valuation (![a, b, t] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (w891295 _ (by assumption)).le
  have hY : ∀ i, NormedField.valuation (![a, b, t'] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (w891295 _ (by assumption)).le
  have h3 := w170726 NormedField.valuation hR ![a, b, t] ![a, b, t'] Z hX hY
    (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi)
    (NormedField.valuation (t - t'))
    (by intro i; rw [w222497]; fin_cases i <;> simp)
    (by intro i; rw [w222497]; fin_cases i <;> simp) Ψ
  rw [← w889619, w512847] at h3
  change NormedField.valuation (MvPolynomial.aeval ![a, b, t] Ψ - MvPolynomial.aeval ![a, b, t'] Ψ -
    (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) ≤
    NormedField.valuation (t - t') * NormedField.valuation (t - t') at h3
  rw [← h, ← h'] at h3
  have e : t - t' - (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ) =
      (t - t') * (1 - MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) := by ring
  rw [e, map_mul, Valuation.map_one_sub_of_lt _ hq, mul_one] at h3
  by_contra w713276
  have hpos : 0 < NormedField.valuation (t - t') :=
    (Valuation.pos_iff _).mpr (sub_ne_zero.mpr w713276)
  have hlt : NormedField.valuation (t - t') < 1 := by
    have : t - t' = t + (-t') := sub_eq_add_neg t t'
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (w891295 t ht) (by rw [Valuation.map_neg]; exact w891295 t' ht'))
  exact absurd h3 (not_le.mpr (mul_lt_of_lt_one_right hpos hlt))

theorem w602650 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (z : F) (a : K) (hε : v (z - algebraMap K F a) < 1) (P : K[X]) (hP : P ≠ 0) :
    v (aeval z P) = v (z - algebraMap K F a) ^ P.rootMultiplicity a := by
  obtain ⟨Q, hQ, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hQa : Q.eval a ≠ 0 := fun h => hdvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap K F a) + algebraMap K F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  have hl := (w591355 v hK z (algebraMap K F a) hz (hK a) Q).2.2
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hl
  have w715335 : v (aeval z Q) = 1 := by
    rw [← hK1 _ hQa]
    exact v.map_eq_of_sub_lt (hl.trans_lt (hε.trans_le (hK1 _ hQa).ge))
  conv_lhs => rw [hQ]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, w715335, mul_one]

theorem w927116 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → u (algebraMap K F s) = 1)
    (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (w184215 : ∀ s : K, s ≠ 0 → u' (algebraMap K F s) = 1)
    (z : F) (a : K) (hπ : z - algebraMap K F a ≠ 0) (hε : u (z - algebraMap K F a) < 1)
    (hε' : u' (z - algebraMap K F a) < 1) (B : F) (hB : B ∈ K⟮z⟯) : u B ≤ 1 ↔ u' B ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K B).mp hB
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  have key : ∀ w : Valuation F Γ₀, (∀ s : K, w (algebraMap K F s) ≤ 1) →
      (∀ s : K, s ≠ 0 → w (algebraMap K F s) = 1) → w (z - algebraMap K F a) < 1 →
      (w (aeval z P / aeval z Q) ≤ 1 ↔ Q.rootMultiplicity a ≤ P.rootMultiplicity a) := by
    intro w h1 h2 h3
    have h0 : 0 < w (z - algebraMap K F a) := (Valuation.pos_iff w).mpr hπ
    rw [map_div₀, w602650 w h1 h2 z a h3 P hP, w602650 w h1 h2 z a h3 Q hQ,
      div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 h3]
  rw [key u hK hK1 hε, key u' hK' w184215 hε']

theorem w888762 {K F : Type*} [Field K] [Field F] [Algebra K F] (S : IntermediateField K F)
    (X : Fin 3 → F) (hX : ∀ i, X i ∈ S) (P : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem s
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hP (hX i)

theorem w182286 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (z η : F) (ε ε' : Γ₀) (hε : ε ≤ 1) (hε' : ε' ≤ 1) (hz : u z ≤ 1) (hz' : u' z ≤ 1)
    (hη : u η ≤ 1) (w018422 : u' η ≤ 1)
    (hx : ∀ N : ℕ, ∃ y ∈ K⟮z⟯, u (η - y) ≤ ε ^ N ∧ u' (η - y) ≤ ε' ^ N)
    (A : F) (hA : A ∈ Algebra.adjoin K {z, η}) :
    u A ≤ 1 ∧ u' A ≤ 1 ∧ ∀ N : ℕ, ∃ B ∈ K⟮z⟯, u (A - B) ≤ ε ^ N ∧ u' (A - B) ≤ ε' ^ N := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx0 =>
    rcases Set.mem_insert_iff.mp hx0 with rfl | hx0
    · exact ⟨hz, hz', fun N => ⟨x, IntermediateField.mem_adjoin_simple_self K x, by simp, by simp⟩⟩
    · rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact ⟨hη, w018422, hx⟩
  | algebraMap s =>
    exact ⟨hK s, hK' s, fun N => ⟨_, IntermediateField.algebraMap_mem _ s, by simp, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨(u.map_add _ _).trans (max_le hx.1 hy.1), (u'.map_add _ _).trans (max_le hx.2.1 hy.2.1),
      fun N => ?_⟩
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    refine ⟨B + C, add_mem hB hC, ?_, ?_⟩ <;> rw [add_sub_add_comm]
    · exact (u.map_add _ _).trans (max_le h1 h3)
    · exact (u'.map_add _ _).trans (max_le h2 h4)
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_, fun N => ?_⟩
    · rw [map_mul]; exact (mul_le_mul' hx.1 hy.1).trans (by rw [mul_one])
    · rw [map_mul]; exact (mul_le_mul' hx.2.1 hy.2.1).trans (by rw [mul_one])
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    have e : x * y - B * C = (x - B) * y + B * (y - C) := by ring
    have hB1 : u B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u.map_sub _ _).trans (max_le hx.1 (h1.trans (pow_le_one₀ zero_le' hε)))
    have w820070 : u' B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u'.map_sub _ _).trans (max_le hx.2.1 (h2.trans (pow_le_one₀ zero_le' hε')))
    refine ⟨B * C, mul_mem hB hC, ?_, ?_⟩ <;> rw [e]
    · refine (u.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h1 hy.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1 h3).trans (by rw [one_mul])
    · refine (u'.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h2 hy.2.1).trans (by rw [mul_one])
      · exact (mul_le_mul' w820070 h4).trans (by rw [one_mul])

theorem w098570 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (w573381 : w877358 (PadicAlgCl p) v) :
    (∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1) ∧
      ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := by
  have h1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := fun s hs =>
    w032742 ((Valuation.ne_zero_iff v).mpr ((_root_.map_ne_zero _).mpr hs)) (w573381.1 _)
      (w573381.2 s)
  refine ⟨fun s => ?_, h1⟩
  by_cases hs : s = 0
  · simp [hs]
  · exact (h1 s hs).le

theorem w735561 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c a : PadicAlgCl p} (ha : w231743 c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) :
    v z ≤ 1 ∧ v (algebraMap _ F c / z) ≤ 1 ∧
      v (algebraMap _ F c / z - algebraMap _ F (c / a)) ≤ v (z - algebraMap _ F a) := by
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap _ F a) + algebraMap _ F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  by_cases hc : c = 0
  · simp [hc, hz]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
  have w350689 := hK1 a ha0
  have w922698 : v z = 1 := by
    have : z = algebraMap _ F a + (z - algebraMap _ F a) := by ring
    rw [this, v.map_add_eq_of_lt_left (by rw [w350689]; exact hε), w350689]
  have w333658 : z ≠ 0 := by intro h; rw [h, map_zero] at w922698; exact zero_ne_one w922698
  have w886568 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  refine ⟨hz, by rw [map_div₀, hK1 c hc, w922698, div_one], ?_⟩
  have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * (-(z - algebraMap _ F a)) / (z * algebraMap _ F a) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, map_mul, map_mul, Valuation.map_neg, hK1 c hc, w922698, w350689]
  simp

theorem w029501 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {a : PadicAlgCl p} (ha : w231743 c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) {s : PadicAlgCl p} (hs : v (η - algebraMap _ F s) < 1) :
    v η ≤ 1 ∧ s = MvPolynomial.eval ![a, c / a, s] Φ := by
  obtain ⟨hz, hw, hwb⟩ := w735561 ha hK hK1 hε
  have hη : v η ≤ 1 := by
    have : η = (η - algebraMap _ F s) + algebraMap _ F s := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hs.le (hK s))
  refine ⟨hη, ?_⟩
  have hm : max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)) < 1 := max_lt hε hs
  have hl := (w442246 v hK ![z, algebraMap _ F c / z, η]
    (fun i => algebraMap _ F (![a, c / a, s] i))
    (by intro i; fin_cases i; exacts [hz, hw, hη]) (fun i => hK _)
    (max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)))
    (by
      intro i; fin_cases i
      exacts [le_max_left _ _, hwb.trans (le_max_left _ _), le_max_right _ _])
    Φ).2.2
  rw [w889619, ← hE.root] at hl
  by_contra w713276
  have h1 := hK1 _ (sub_ne_zero.mpr w713276)
  have e : algebraMap (PadicAlgCl p) F (s - MvPolynomial.eval ![a, c / a, s] Φ) =
      -(η - algebraMap _ F s) + (η - algebraMap _ F (MvPolynomial.eval ![a, c / a, s] Φ)) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact le_max_right _ _) hl)
  rw [h1] at this
  exact absurd (this.trans_lt hm) (lt_irrefl 1)

theorem w231912 {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {A Q B C : F} (hQ : Q ≠ 0) (h1 : v (A - B) < v Q) (h2 : v (Q - C) < v Q) :
    v (A / Q) ≤ 1 ↔ v (B / C) ≤ 1 := by
  have hC : v C = v Q := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact h2)
  have hpos : 0 < v Q := (Valuation.pos_iff v).mpr hQ
  rw [map_div₀, map_div₀, div_le_one₀ hpos, hC, div_le_one₀ hpos]
  constructor
  · intro h
    have : B = A - (A - B) := by ring
    rw [this]; exact (v.map_sub _ _).trans (max_le h h1.le)
  · intro h
    have : A = B + (A - B) := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le h h1.le)

theorem w045753 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a : PadicAlgCl p} (ha : w231743 c a) {u u' : Valuation F Γ}
    (hu : w877358 (PadicAlgCl p) u) (h1 : u (z - algebraMap _ F a) < 1) {t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (h2 : u (η - algebraMap _ F t) < 1) (hu' : w240037 z η a u') : ∀ g, u g ≤ 1 ↔ u' g ≤ 1 := by
  obtain ⟨hK, hK1⟩ := w098570 hu
  obtain ⟨hK', w184215⟩ := w098570 hu'.1
  have hε' : u' (z - algebraMap _ F a) < 1 := w801062 (hu'.1.1 _) hu'.2.1
  obtain ⟨t', w174704, w193114⟩ := hu'.2.2
  have hπ : z - algebraMap _ F a ≠ 0 := by
    intro h
    exact hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  obtain ⟨hz, hw, hwb⟩ := w735561 ha hK hK1 h1
  obtain ⟨hz', hw', w135824⟩ := w735561 ha hK' w184215 hε'
  obtain ⟨hη, w022064⟩ := w029501 hE ha hK hK1 h1 h2
  obtain ⟨w018422, w200568⟩ := w029501 hE ha hK' w184215 hε' w193114
  have hb : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have hpos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hpos]; exact h
  have w654578 : t = t' := w835412 Φ hE.int hE.one ha.1 hb ht w174704 w022064 w200568
  subst w654578
  have hd : 1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    have := w258939 Φ hE.int hE.one ha.1 hb ht
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl 1 this
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → F, x 0 = algebraMap _ F t ∧ ∀ k, x (k + 1) =
      x k - (x k - MvPolynomial.aeval ![z, algebraMap _ F c / z, x k] Φ) /
        algebraMap _ F (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ)) :=
    ⟨fun n => Nat.rec (algebraMap _ F t) (fun _ y => y - (y - MvPolynomial.aeval
      ![z, algebraMap _ F c / z, y] Φ) / algebraMap _ F
        (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ))) n, rfl, fun _ => rfl⟩
  have hN := w326496 u hK hK1 Φ z _ η a (c / a) t hz hw hwb h1 hE.root w022064 hd h2 x hx0 hxs
  have hN' := w326496 u' hK' w184215 Φ z _ η a (c / a) t hz' hw' w135824 hε' hE.root w022064 hd
    w193114 x hx0 hxs
  have hxm : ∀ k, x k ∈ (PadicAlgCl p)⟮z⟯ := by
    intro k
    induction k with
    | zero => rw [hx0]; exact IntermediateField.algebraMap_mem _ t
    | succ k ih =>
      rw [hxs k]
      refine sub_mem ih (div_mem (sub_mem ih (w888762 _ _ ?_ Φ))
        (IntermediateField.algebraMap_mem _ _))
      intro i
      fin_cases i
      · exact IntermediateField.mem_adjoin_simple_self _ z
      · exact div_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self _ z)
      · exact ih
  have hx : ∀ N : ℕ, ∃ y ∈ (PadicAlgCl p)⟮z⟯, u (η - y) ≤ u (z - algebraMap _ F a) ^ N ∧
      u' (η - y) ≤ u' (z - algebraMap _ F a) ^ N := by
    intro N
    refine ⟨x N, hxm N, (hN N).trans ?_, (hN' N).trans ?_⟩
    · rw [pow_succ]; exact (mul_le_mul' le_rfl h1.le).trans (by rw [mul_one])
    · rw [pow_succ]; exact (mul_le_mul' le_rfl hε'.le).trans (by rw [mul_one])
  intro g
  have hg : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨A, hA, Q, hQ, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  by_cases w307765 : Q = 0
  · simp [w307765]
  have w281554 := w182286 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη w018422 hx A hA
  have w555955 := w182286 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη w018422 hx Q hQ
  obtain ⟨w966260, hN1⟩ := w386623 (hu.1 _) (hu.1 Q) ((Valuation.ne_zero_iff u).mpr w307765) h1
  obtain ⟨N2, hN2⟩ :=
    w386623 (hu'.1.1 _) (hu'.1.1 Q) ((Valuation.ne_zero_iff u').mpr w307765) hε'
  have hM1 : u (z - algebraMap _ F a) ^ (w966260 + N2) < u Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' h1.le (Nat.le_add_right _ _)) hN1
  have hM2 : u' (z - algebraMap _ F a) ^ (w966260 + N2) < u' Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' hε'.le (Nat.le_add_left _ _)) hN2
  obtain ⟨w418024, hBA, a1, a2⟩ := w281554.2.2 (w966260 + N2)
  obtain ⟨w656049, w898619, w087246, w105579⟩ := w555955.2.2 (w966260 + N2)
  rw [w231912 u w307765 (a1.trans_lt hM1) (w087246.trans_lt hM1),
    w231912 u' w307765 (a2.trans_lt hM2) (w105579.trans_lt hM2)]
  exact w927116 u u' hK hK1 hK' w184215 z a hπ h1 hε' _ (div_mem hBA w898619)

theorem w730247 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [w553964, w875373]

theorem w798294 : w875373 (1 : Γ) = 0 := by
  simp [w875373]
  rfl

theorem w626540 (γ : Γ) (h : γ ≠ 0) (h1 : w553964 γ = 0) (h2 : w875373 γ = 0) : γ = 1 := by
  rw [w730247 γ h, h1, h2]
  rfl

theorem w487281 (γ : Γ) (h1 : w553964 γ = 0) (h2 : 0 < w875373 γ) : γ < 1 := by
  have h : γ ≠ 0 := by
    rintro rfl
    simp [w875373] at h2
  rw [w730247 γ h, h1, ← WithZero.coe_one, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), -w875373 γ) < toLex ((0 : ℝ), (0 : ℤ))
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by omega⟩)

theorem w083361 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem w919942 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem w275893 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u)
    {t : PadicAlgCl p} (ht : t ≠ 0) : u (algebraMap _ F t) = 1 :=
  w626540 _ ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 ht)) (hu.1 _) (hu.2 t)

theorem w714656 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (w275893 hu ht).le

theorem w237949 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (h : u (x - algebraMap _ F x0) < 1) : u x ≤ 1 := by
  have := Valuation.map_add u (x - algebraMap _ F x0) (algebraMap _ F x0)
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le (w714656 hu x0))

theorem w187855 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {x y : F}
    {x0 w253539 : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1)
    (hy : u (y - algebraMap _ F w253539) < 1) : u (x * y - algebraMap _ F (x0 * w253539)) < 1 := by
  have e : x * y - algebraMap _ F (x0 * w253539) =
      x * (y - algebraMap _ F w253539) + (x - algebraMap _ F x0) * algebraMap _ F w253539 := by
    rw [map_mul]
    ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact w083361 (w237949 hu hx) hy
  · rw [map_mul]
    exact w919942 hx (w714656 hu w253539)

theorem w871596 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1) (n : ℕ) :
    u (x ^ n - algebraMap _ F (x0 ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w187855 hu ih hx

theorem w966109 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem w956213 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : w240037 z η a u) : ∀ x ∈ Algebra.adjoin (PadicAlgCl p) {z, η}, u x ≤ 1 := by
  have hz : u z ≤ 1 := w237949 hu.1 (w487281 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num))
  obtain ⟨t, -, ht⟩ := hu.2.2
  have hη : u η ≤ 1 := w237949 hu.1 ht
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hz
    · exact hη
  | algebraMap r => exact w714656 hu.1 r
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem w407924 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : w240037 z η a u) (q : (PadicAlgCl p)[X]) (hq : q.eval a ≠ 0) (h : F)
    (hh : u (aeval z q * h) ≤ 1) : u h ≤ 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  have h1 : aeval z q - algebraMap _ F (q.eval a) = (z - algebraMap _ F a) * aeval z s := by
    have := congrArg (aeval z) hs
    simpa [map_sub, map_mul] using this
  have w484762 : z ∈ Algebra.adjoin (PadicAlgCl p) {z, η} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : u (aeval z s) ≤ 1 := by
    refine w956213 hu _ ?_
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  have h3 : u (aeval z q) = 1 := by
    have h4 : u (aeval z q - algebraMap _ F (q.eval a)) < u (algebraMap _ F (q.eval a)) := by
      rw [h1, w275893 hu.1 hq, map_mul]
      exact w919942
        (w487281 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)) h2
    rw [Valuation.map_eq_of_sub_lt _ h4, w275893 hu.1 hq]
  rwa [map_mul, h3, one_mul] at hh

theorem w274641 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hint : IsIntegral (PadicAlgCl p)⟮z⟯ η)
    (hgen : (PadicAlgCl p)⟮z, η⟯ = ⊤) (h : F) : ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧
      aeval z q * h ∈ Algebra.adjoin (PadicAlgCl p) {z, η} := by
  let R := Algebra.adjoin (PadicAlgCl p) {z, η}
  have w667592 : η ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have w920755 : ∀ q : (PadicAlgCl p)[X], aeval z q ∈ R := fun q =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  let S : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { carrier := {h | ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧ aeval z q * h ∈ R}
      mul_mem' := by
        rintro x y ⟨w087246, h1, hx⟩ ⟨w105579, h2, hy⟩
        refine ⟨w087246 * w105579, mul_ne_zero h1 h2, ?_⟩
        rw [map_mul]
        convert R.mul_mem hx hy using 1
        ring
      add_mem' := by
        rintro x y ⟨w087246, h1, hx⟩ ⟨w105579, h2, hy⟩
        refine ⟨w087246 * w105579, mul_ne_zero h1 h2, ?_⟩
        have := R.add_mem (R.mul_mem (w920755 w105579) hx) (R.mul_mem (w920755 w087246) hy)
        rw [map_mul]
        convert this using 1
        ring
      algebraMap_mem' := by
        intro r
        obtain ⟨P, Q, hr⟩ := (mem_adjoin_simple_iff (PadicAlgCl p) (r : F)).1 r.2
        by_cases hQ : aeval z Q = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have : algebraMap (PadicAlgCl p)⟮z⟯ F r = 0 := by
            rw [IntermediateField.algebraMap_apply, hr, hQ, div_zero]
          rw [this, mul_zero]
          exact R.zero_mem
        · refine ⟨Q, fun h0 => hQ (by rw [h0, map_zero]), ?_⟩
          rw [IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hQ]
          exact w920755 P }
  have hS : Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨1, one_ne_zero, by simpa using w667592⟩)
  have htop : (PadicAlgCl p)⟮z⟯⟮η⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := PadicAlgCl p), adjoin_simple_adjoin_simple, hgen]
  have hmem : h ∈ (PadicAlgCl p)⟮z⟯⟮η⟯ := by
    rw [htop]
    trivial
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hmem
  exact hS hmem

theorem w245563 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 = 1 - ∑ d ∈ Φ.support,
      if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [coeff_sub, coeff_X_one, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.algebraMap_apply]
  rw [← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp only [mul_assoc]

theorem w696730 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a : PadicAlgCl p}
    {u : Valuation F Γ} (hu : w240037 z η a u) (ha : a ≠ 0) (w350689 : ‖a‖ < 1)
    (hc : ‖c‖ < ‖a‖) : IsIntegral (PadicAlgCl p)⟮z⟯ η := by
  have hza : u (z - algebraMap _ F a) < 1 :=
    w487281 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have w922698 : u z = 1 := by
    have h4 : u (z - algebraMap _ F a) < u (algebraMap _ F a) := by
      rwa [w275893 hu.1 ha]
    rw [Valuation.map_eq_of_sub_lt _ h4, w275893 hu.1 ha]
  have w333658 : z ≠ 0 := by
    rintro rfl
    simp at w922698
  have ha0 : algebraMap _ F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hw : u (algebraMap _ F c / z - algebraMap _ F (c / a)) < 1 := by
    have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
        algebraMap _ F c * (algebraMap _ F a - z) * (z * algebraMap _ F a)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_mul, w922698, w275893 hu.1 ha, one_mul,
      inv_one, mul_one, Valuation.map_sub_swap]
    exact w083361 (w714656 hu.1 c) hza
  have hca : ‖c / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    exact hc
  set e : PadicAlgCl p := ∑ d ∈ Φ.support,
    if 1 = d 2 then Φ.coeff d * a ^ d 0 * (c / a) ^ d 1 else 0 with he
  have hnorm : ‖e‖ < 1 := by
    refine w966109 _ _ fun d _ => ?_
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
        · have hd : d = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, ← h2]
          rw [h0, h1, pow_zero, pow_zero, mul_one, mul_one, hd]
          exact hE.one
        · rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have h5 := hE.int d
          have w911673 : ‖a‖ ^ d 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) w350689.le
          have h7 : ‖c / a‖ ^ d 1 < 1 := pow_lt_one₀ (norm_nonneg _) hca (by omega)
          calc _ ≤ 1 * 1 * ‖c / a‖ ^ d 1 := by gcongr
            _ < 1 := by simpa using h7
      · rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h5 := hE.int d
        have w911673 : ‖a‖ ^ d 0 < 1 := pow_lt_one₀ (norm_nonneg _) w350689 (by omega)
        have h7 : ‖c / a‖ ^ d 1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hca.le
        calc _ ≤ 1 * ‖a‖ ^ d 0 * 1 := by gcongr
          _ < 1 := by simpa using w911673
    · simp
  have w337904 : u ((∑ d ∈ Φ.support, if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 *
      (algebraMap _ F c / z) ^ d 1 else 0) - algebraMap _ F e) < 1 := by
    rw [he, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt u one_ne_zero fun d _ => ?_
    split_ifs
    · refine w187855 hu.1 (w187855 hu.1 ?_ (w871596 hu.1 hza _))
        (w871596 hu.1 hw _)
      simp
    · simp
  have w713276 : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [w245563, sub_ne_zero]
    intro h1
    rw [← h1] at w337904
    have h2 : (1 : PadicAlgCl p) - e ≠ 0 := by
      intro h3
      rw [sub_eq_zero] at h3
      rw [← h3, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have h3 := w275893 hu.1 h2
    rw [map_sub, map_one] at h3
    rw [h3] at w337904
    exact lt_irrefl _ w337904
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hE.least]
    exact Nat.lt_of_lt_of_le one_pos (le_natDegree_of_ne_zero w713276)
  have := Module.finite_of_finrank_pos hpos
  exact IsIntegral.of_finite _ _

theorem w862604 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F) (hg : g ≠ 0) :
    {a | w231743 c a ∧ w875373 (u a g) ≠ 0}.Finite := by
  obtain ⟨a0, ha0⟩ := w234287 hE.thin
  have hc : ‖c‖ < ‖a0‖ := by simpa using ha0.2.2.2
  have hIn : w231743 c a0 := ⟨ha0.2.2.1, Or.inr hc⟩
  have hint := w696730 hE (hu a0 hIn) ha0.2.1 ha0.2.2.1 hc
  obtain ⟨w087246, w094685, h1⟩ := w274641 hint hE.gen g
  obtain ⟨w105579, w423175, h2⟩ := w274641 hint hE.gen g⁻¹
  refine ((Polynomial.finite_setOfPred_isRoot w094685).union
    (Polynomial.finite_setOfPred_isRoot w423175)).subset ?_
  rintro a ⟨ha, w713276⟩
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hmem
  apply w713276
  have hg1 := w407924 (hu a ha) w087246 hmem.1 g (w956213 (hu a ha) _ h1)
  have hg2 := w407924 (hu a ha) w105579 hmem.2 g⁻¹ (w956213 (hu a ha) _ h2)
  have h3 : u a g = 1 := by
    refine le_antisymm hg1 ?_
    by_contra h4
    rw [not_le] at h4
    have h5 := w919942 h4 hg2
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h5
    exact lt_irrefl _ h5
  rw [h3]
  exact w798294

theorem w078509 {γ : Γ} (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) : γ < 1 ↔ w553964 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  rw [ho, neg_eq_zero] at w088828
  rw [hl, WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp [w088828]

theorem w480587 {γ : Γ} (h0 : γ ≠ 0) (hlg : w553964 γ = 0) (w088828 : w875373 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  rw [hl] at hlg
  rw [ho, neg_eq_zero] at w088828
  have : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    exact Prod.ext (by simpa using hlg) (by simpa using w088828)
  rw [← WithZero.coe_one]
  congr 1

theorem w577093 {γ : Γ} (h0 : γ ≠ 0) (hlg : w553964 γ = 0) (w088828 : 0 < w875373 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  rw [hl] at hlg
  rw [ho] at w088828
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨by simpa using hlg, by simp; omega⟩

theorem w034169 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp [w875373]
  rfl

namespace w707923

def w286220 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ) (r1 r2 : ℝ)
    (x : F) : Prop :=
  ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ L : (PadicAlgCl p)[X], ∃ m : ℕ, (r1 = 0 → m = 0) ∧
    ∀ a ρ, w668408 c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F ε)

theorem w720347 {K : Type} [Field K] (q : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) : ∃ A : Fin 3 → MvPolynomial (Fin 3) K,
      P - MvPolynomial.C (MvPolynomial.eval q P) =
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * A i ∧
      MvPolynomial.eval q (A 2) = MvPolynomial.eval q (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA, hA2⟩ := hP
    obtain ⟨B, hB, w347809⟩ := hQ
    refine ⟨A + B, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      linear_combination hA + hB
    · simp [hA2, w347809]
  | mul_X P n hP =>
    obtain ⟨A, hA, hA2⟩ := hP
    refine ⟨fun i => A i * MvPolynomial.X n +
      if i = n then MvPolynomial.C (MvPolynomial.eval q P) else 0, ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hA ⊢
      fin_cases n <;> simp <;> linear_combination (MvPolynomial.X _) * hA
    · fin_cases n <;> simp [hA2, MvPolynomial.pderiv_X] <;> ring

theorem w115112 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (w000881 : ∀ i, u (ev i) ≤ 1)
    (P : MvPolynomial (Fin 3) K) : u (MvPolynomial.aeval ev P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hK a
  | add P Q hP hQ =>
    rw [map_add]
    exact u.map_add_le hP hQ
  | mul_X P n hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul]
    exact mul_le_one' hP (w000881 n)

theorem w042958 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (w000881 : ∀ i, u (ev i) ≤ 1)
    (pt : Fin 3 → K) (w167635 : ∀ i, u (ev i - algebraMap K F (pt i)) < 1)
    (P : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1 := by
  obtain ⟨A, hA, -⟩ := w720347 pt P
  have h := congrArg (MvPolynomial.aeval ev) hA
  simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  rw [h, Fin.sum_univ_three]
  have hi : ∀ i, u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i)) < 1 := by
    intro i
    calc u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i))
        = u (ev i - algebraMap K F (pt i)) * u (MvPolynomial.aeval ev (A i)) := map_mul _ _ _
      _ ≤ u (ev i - algebraMap K F (pt i)) :=
          mul_le_of_le_one_right' (w115112 u hK ev w000881 (A i))
      _ < 1 := w167635 i
  exact u.map_add_lt (u.map_add_lt (hi 0) (hi 1)) (hi 2)

theorem w580661 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {k : K} (hk : k ≠ 0) : u (algebraMap K F k) = 1 :=
  w480587 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hk)) (hu.1 _) (hu.2 k)

theorem w124725 {γ : Γ} (h0 : γ ≠ 0) (hlg : w553964 γ = 0) (h1 : γ ≤ 1) :
    0 ≤ w875373 γ := by
  by_contra hneg
  have w713276 : γ ≠ 1 := by
    rintro rfl
    rw [w034169] at hneg
    exact hneg le_rfl
  have hlt : γ < 1 := lt_of_le_of_ne h1 w713276
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  rw [hl] at hlg
  rw [ho] at hneg
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at hlt
  rcases hlt with h | ⟨_, h⟩
  · simp [hlg] at h
  · simp at h
    omega

theorem w599184 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hw : ∀ w : Multiplicative (ℝ ×ₗ ℤ), w875373 (w : Γ) = -(ofLex (Multiplicative.toAdd w)).2 := by
    intro w
    simp [w875373]
  rw [← WithZero.coe_mul, hw, hw, hw, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w340686 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (w752278 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (S : MvPolynomial (Fin 3) K) (hS : MvPolynomial.eval pt S ≠ 0) :
    u (MvPolynomial.aeval ev S) = 1 := by
  have h1 := w580661 (F := F) hu hS
  rw [← h1]
  apply u.map_eq_of_sub_lt
  rw [h1]
  exact w752278 S

theorem w097842 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (h0 : w875373 (u (ev 0 - algebraMap K F (pt 0))) = 1)
    (hle : ∀ P : MvPolynomial (Fin 3) K, u (MvPolynomial.aeval ev P) ≤ 1)
    (w752278 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (w979360 : MvPolynomial (Fin 3) K)
    (h1 : ev 1 - algebraMap K F (pt 1) =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev w979360)
    (B G2 : MvPolynomial (Fin 3) K) (hB : MvPolynomial.eval pt B ≠ 0)
    (h2 : (ev 2 - algebraMap K F (pt 2)) * MvPolynomial.aeval ev B =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev G2) :
    ∀ N : ℕ, ∀ A : MvPolynomial (Fin 3) K, MvPolynomial.aeval ev A ≠ 0 →
      w875373 (u (MvPolynomial.aeval ev A)) = N → ∃ k : ℕ, ∃ P S : MvPolynomial (Fin 3) K,
        MvPolynomial.eval pt P ≠ 0 ∧ MvPolynomial.eval pt S ≠ 0 ∧
        MvPolynomial.aeval ev A * MvPolynomial.aeval ev S =
          (ev 0 - algebraMap K F (pt 0)) ^ k * MvPolynomial.aeval ev P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hA hN
  by_cases w671926 : MvPolynomial.eval pt A = 0
  · obtain ⟨D, hD, -⟩ := w720347 pt A
    rw [w671926, map_zero, sub_zero] at hD
    have w739702 := congrArg (MvPolynomial.aeval ev) hD
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Fin.sum_univ_three] at w739702
    have hCe : MvPolynomial.aeval ev A * MvPolynomial.aeval ev B =
        (ev 0 - algebraMap K F (pt 0)) *
          MvPolynomial.aeval ev ((D 0 + w979360 * D 1) * B + G2 * D 2) := by
      simp only [map_add, map_mul]
      rw [w739702, h1]
      linear_combination (MvPolynomial.aeval ev (D 2)) * h2
    have he0 : ev 0 - algebraMap K F (pt 0) ≠ 0 := by
      intro h
      rw [h, map_zero] at h0
      simp [w875373] at h0
    have w955620 := w340686 hu ev pt w752278 B hB
    have w068587 : MvPolynomial.aeval ev B ≠ 0 := by
      intro h
      rw [h, map_zero] at w955620
      exact zero_ne_one w955620
    have w166251 : MvPolynomial.aeval ev ((D 0 + w979360 * D 1) * B + G2 * D 2) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hCe
      exact mul_ne_zero hA w068587 hCe
    have w088828 := congrArg (fun y => w875373 (u y)) hCe
    simp only [map_mul] at w088828
    rw [w599184 ((u.ne_zero_iff).mpr hA) ((u.ne_zero_iff).mpr w068587),
      w599184 ((u.ne_zero_iff).mpr he0) ((u.ne_zero_iff).mpr w166251), w955620,
      w034169, h0, hN] at w088828
    have w801130 := w124725 ((u.ne_zero_iff).mpr w166251) (hu.1 _) (hle _)
    obtain ⟨k, P, S, hP, hS, hk⟩ := ih (N - 1) (by omega) _ w166251 (by omega)
    refine ⟨k + 1, P, S * B, hP, by simp [hS, hB], ?_⟩
    rw [map_mul]
    linear_combination (MvPolynomial.aeval ev S) * hCe + (ev 0 - algebraMap K F (pt 0)) * hk
  · exact ⟨0, A, 1, w671926, by simp, by simp⟩

theorem w643249 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (w313712 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  obtain ⟨r, hr0, hr1, w312926, hrq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ r ∧ ∀ i, ‖q i‖ ≤ r := by
    refine ⟨max ‖Φ.coeff (Finsupp.single 2 1)‖ (max ‖q 0‖ (max ‖q 1‖ ‖q 2‖)),
      by positivity, by simp [w313712, hq], le_max_left _ _, ?_⟩
    intro i
    fin_cases i <;> simp
  refine lt_of_le_of_lt ?_ hr1
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun d _ => ?_
  rw [MvPolynomial.coeff_pderiv, norm_mul, norm_mul, norm_prod]
  have hc : ‖Φ.coeff (d + Finsupp.single 2 1)‖ ≤ 1 := hint _
  have hn : ‖((d 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (d 2 + 1)
    push_cast at this
    exact this
  have hpr : ∀ i, ‖q i ^ d i‖ ≤ 1 := fun i => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq i).le
  by_cases hd : d = 0
  · subst hd
    simpa using w312926
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    have hpi : ‖q i ^ d i‖ ≤ r := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hq i).le hi).trans (hrq i)
    have w728137 : ∏ j, ‖q j ^ d j‖ ≤ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_mul hpi (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hpr j)
        (Finset.prod_nonneg fun j _ => norm_nonneg _) hr0).trans_eq (mul_one r)
    calc _ ≤ 1 * 1 * r := by gcongr
      _ = r := by ring

theorem w563543 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {b t : PadicAlgCl p} (hb : w231743 c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (x : F) (hx : x ≠ 0) :
    ∃ n : ℤ, ∃ P S : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.eval ![b, c / b, t] P ≠ 0 ∧ MvPolynomial.eval ![b, c / b, t] S ≠ 0 ∧
      x = (z - algebraMap _ F b) ^ n * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S := by
  obtain ⟨hPl, w068834, -⟩ := hu b hb
  have hconst : ∀ k : PadicAlgCl p, k ≠ 0 → u b (algebraMap _ F k) = 1 :=
    fun k hk => w580661 hPl hk
  have hK : ∀ k : PadicAlgCl p, u b (algebraMap _ F k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [hconst k hk]
  have w214720 : z - algebraMap _ F b ≠ 0 := by
    intro h
    rw [h, map_zero] at w068834
    simp [w875373] at w068834
  have hzb : u b (z - algebraMap _ F b) < 1 :=
    w577093 ((u b).ne_zero_iff.mpr w214720) (hPl.1 _) (by rw [w068834]; norm_num)
  have hz : u b z ≤ 1 := by
    have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
    rw [e]
    exact (u b).map_add_le (hK b) hzb.le
  have w333658 : z ≠ 0 := hE.free.ne_zero
  have hcb : c = 0 ∨ b ≠ 0 := by
    rcases hb.2 with h | h
    · exact Or.inl h
    · right
      rintro rfl
      simp at h
      linarith [norm_nonneg c]
  have hcz : u b (algebraMap _ F c / z) ≤ 1 := by
    rcases hcb with hc | w055743
    · simp [hc]
    · have hzu : u b z = 1 := by
        have e := (u b).map_eq_of_sub_lt (x := algebraMap _ F b) (y := z)
          (by rw [hconst b w055743]; exact hzb)
        rw [e, hconst b w055743]
      rw [map_div₀, hzu, div_one]
      exact hK c
  have hη : u b η ≤ 1 := by
    have e : η = algebraMap _ F t + (η - algebraMap _ F t) := by ring
    rw [e]
    exact (u b).map_add_le (hK t) hbt.le
  have w534316 : algebraMap _ F c / z - algebraMap _ F (c / b) =
      (z - algebraMap _ F b) * (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) := by
    rcases hcb with hc | w055743
    · simp [hc]
    · have hb' : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr w055743
      rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hX : u b (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) ≤ 1 := by
    rw [map_mul, Valuation.map_neg]
    exact mul_le_one' hcz (hK _)
  have w000881 : ∀ i, u b (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simpa using hcz
    · simpa using hη
  have w167635 : ∀ i, u b (![z, algebraMap _ F c / z, η] i -
      algebraMap _ F (![b, c / b, t] i)) < 1 := by
    intro i
    fin_cases i
    · simpa using hzb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [w534316, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hX) hzb
    · simpa using hbt
  have hle := w115112 (u b) hK _ w000881
  have w752278 := w042958 (u b) hK _ w000881 _ w167635
  have w257995 : MvPolynomial.eval ![b, c / b, t] Φ = t := by
    have h := w752278 Φ
    rw [← hE.root] at h
    by_contra w713276
    have hlt : u b (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) < 1 := by
      have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
          (η - algebraMap _ F t) + -(η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
        rw [map_sub]
        ring
      rw [e]
      exact (u b).map_add_lt hbt (by rw [Valuation.map_neg]; exact h)
    rw [hconst _ (sub_ne_zero.mpr w713276)] at hlt
    exact lt_irrefl _ hlt
  have w466181 : ‖c / b‖ < 1 := by
    rcases hb.2 with h | h
    · simp [h]
    · have w743982 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one w743982]
      exact h
  obtain ⟨w300195, w728882, w371257⟩ := w720347 ![b, c / b, t] Φ
  have hβ : ‖MvPolynomial.eval ![b, c / b, t] (w300195 2)‖ < 1 := by
    rw [w371257]
    refine w643249 Φ hE.int hE.one _ ?_
    intro i
    fin_cases i
    · simpa using hb.1
    · simpa using w466181
    · simpa using ht
  have hB1 : MvPolynomial.eval ![b, c / b, t] (1 - w300195 2) ≠ 0 := by
    intro h
    rw [map_sub, map_one, sub_eq_zero] at h
    rw [← h, norm_one] at hβ
    exact lt_irrefl _ hβ
  have w860464 : ![z, algebraMap _ F c / z, η] 1 - algebraMap _ F (![b, c / b, t] 1) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_neg,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simpa using w534316
  have w282888 := congrArg (MvPolynomial.aeval ![z, algebraMap _ F c / z, η]) w728882
  simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    w257995, Fin.sum_univ_three, ← hE.root] at w282888
  have h2' : (![z, algebraMap _ F c / z, η] 2 - algebraMap _ F (![b, c / b, t] 2)) *
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (1 - w300195 2) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (w300195 0 + (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) * w300195 1) := by
    rw [map_sub, map_one, map_add, map_mul _ _ (w300195 1), mul_add, ← mul_assoc, ← w860464]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons] at w282888 ⊢
    linear_combination w282888
  have key := w097842 hPl ![z, algebraMap _ F c / z, η] ![b, c / b, t]
    (by simpa using w068834) hle w752278 _ w860464 _ _ hB1 h2'
  have hx' : x ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx'
  have hrange : Algebra.adjoin (PadicAlgCl p) {z, η} ≤
      (MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap _ F c / z, η]).range := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 0, by simp⟩
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 2, by simp⟩
  obtain ⟨A, rfl⟩ := (AlgHom.mem_range _).mp (hrange hr)
  obtain ⟨B, rfl⟩ := (AlgHom.mem_range _).mp (hrange hs)
  obtain ⟨w671926, hB0⟩ := div_ne_zero_iff.mp hx
  have hnn : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 →
      w875373 (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q)) =
        ((w875373 (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q))).toNat : ℤ) :=
    fun Q hQ => (Int.toNat_of_nonneg
      (w124725 ((u b).ne_zero_iff.mpr hQ) (hPl.1 _) (hle Q))).symm
  obtain ⟨k, w047994, S1, hP1, hS1, e1⟩ := key _ A w671926 (hnn A w671926)
  obtain ⟨j, w260135, w649985, hP2, hS2, e2⟩ := key _ B hB0 (hnn B hB0)
  simp only [Matrix.cons_val_zero] at e1 e2
  have w713276 : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.eval ![b, c / b, t] Q ≠ 0 →
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 := by
    intro Q hQ h
    have hu1 := w340686 hPl _ _ w752278 Q hQ
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨(k : ℤ) - j, w047994 * w649985, S1 * w260135, by simp [hP1, hS2], by simp [hS1, hP2], ?_⟩
  have eA : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A =
      (z - algebraMap _ F b) ^ k * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] w047994 /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S1 := by
    rw [eq_div_iff (w713276 S1 hS1)]
    exact e1
  have eB : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] B =
      (z - algebraMap _ F b) ^ j * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] w260135 /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] w649985 := by
    rw [eq_div_iff (w713276 w649985 hS2)]
    exact e2
  have w298825 := w713276 w260135 hP2
  have w430054 := w713276 S1 hS1
  have w236505 := w713276 w649985 hS2
  rw [eA, eB, zpow_sub₀ w214720, zpow_natCast, zpow_natCast, map_mul, map_mul]
  field_simp

theorem w889841 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0)
    (w278936 : w875373 γ' = 0) (h : w553964 γ ≤ w553964 γ') : γ ≤ γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [w553964]
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [w875373]
  have hl' : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [w553964]
  have ho' : w875373 (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [w875373]
  rw [hl, hl'] at h
  rw [ho, neg_eq_zero] at w088828
  rw [ho', neg_eq_zero] at w278936
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [w088828, w278936]⟩

theorem w153106 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0)
    (w278936 : w875373 γ' = 0) (h : w553964 γ < w553964 γ') : γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  have hl : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [w553964]
  have hl' : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [w553964]
  rw [hl, hl'] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem w159976 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (w088828 : ∀ g, w875373 (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ ≤ ‖a'‖) : w (algebraMap _ F a) ≤ w (algebraMap _ F a') := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ha (norm_le_zero_iff.mp h)
  apply w889841
  · simpa using ha
  · simpa using ha'
  · exact w088828 _
  · exact w088828 _
  · rw [hlg, hlg]
    exact Real.log_le_log (norm_pos_iff.mpr ha) h

theorem w951314 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (w088828 : ∀ g, w875373 (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ < ‖a'‖) : w (algebraMap _ F a) < w (algebraMap _ F a') := by
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg a))
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ha'))
  apply w153106
  · simpa using ha
  · simpa using ha'
  · exact w088828 _
  · exact w088828 _
  · rw [hlg, hlg]
    exact Real.log_lt_log (norm_pos_iff.mpr ha) h

theorem w731175 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ : Γ}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : w (a - b) ≤ δ) (k : ℕ) : w (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w a ^ k * w (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' ha k) hab
        _ = δ := one_mul δ
    · rw [map_mul]
      calc w (a ^ k - b ^ k) * w b ≤ δ * 1 := mul_le_mul' ih hb
        _ = δ := mul_one δ

theorem w042661 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ μ : Γ}
    (hμ : μ ≤ 1) (ha : w a ≤ μ) (hb : w b ≤ μ) (hab : w (a - b) ≤ δ) (k : ℕ) (hk : 2 ≤ k) :
    w (a ^ k - b ^ k) ≤ μ * δ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : a ^ (j + 2) - b ^ (j + 2) = a ^ (j + 1) * (a - b) + (a ^ (j + 1) - b ^ (j + 1)) * b := by
    ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_pow]
    refine mul_le_mul' ?_ hab
    calc w a ^ (j + 1) = w a ^ j * w a := pow_succ _ _
      _ ≤ 1 * μ := mul_le_mul' (pow_le_one' (ha.trans hμ) j) ha
      _ = μ := one_mul μ
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hb (w731175 w (ha.trans hμ) (hb.trans hμ) hab _)

theorem w442762 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (x : Fin 3 → F) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval x P =
      ∑ m ∈ P.support, algebraMap _ F (P.coeff m) * ∏ i, x i ^ m i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem w503167 {F : Type} [Field F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (m : Fin 3 →₀ ℕ) : w (∏ i, x i ^ m i - ∏ i, y i ^ m i) ≤ δ := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hA : ∀ i, w (x i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hx i) _
  have hB : ∀ i, w (y i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hy i) _
  have hD : ∀ i, w (x i ^ m i - y i ^ m i) ≤ δ := fun i =>
    w731175 w (hx i) (hy i) (hxy i) _
  have e : x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 - y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2 =
      (x 0 ^ m 0 - y 0 ^ m 0) * (x 1 ^ m 1 * x 2 ^ m 2) +
        (y 0 ^ m 0 * (x 1 ^ m 1 - y 1 ^ m 1) * x 2 ^ m 2 +
          y 0 ^ m 0 * y 1 ^ m 1 * (x 2 ^ m 2 - y 2 ^ m 2)) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (x 0 ^ m 0 - y 0 ^ m 0) * (w (x 1 ^ m 1) * w (x 2 ^ m 2)) ≤ δ * (1 * 1) :=
          mul_le_mul' (hD 0) (mul_le_mul' (hA 1) (hA 2))
      _ = δ := by rw [mul_one, mul_one]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (x 1 ^ m 1 - y 1 ^ m 1) * w (x 2 ^ m 2) ≤ 1 * δ * 1 :=
          mul_le_mul' (mul_le_mul' (hB 0) (hD 1)) (hA 2)
      _ = δ := by rw [mul_one, one_mul]
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (y 1 ^ m 1) * w (x 2 ^ m 2 - y 2 ^ m 2) ≤ 1 * 1 * δ :=
          mul_le_mul' (mul_le_mul' (hB 0) (hB 1)) (hD 2)
      _ = δ := by rw [one_mul, one_mul]

theorem w186560 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ B : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, w (algebraMap _ F (P.coeff m)) ≤ B) :
    w (MvPolynomial.aeval x P - MvPolynomial.aeval y P) ≤ B * δ := by
  rw [w442762, w442762, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  exact mul_le_mul' (hB m) (w503167 w hx hy hxy m)

theorem w647364 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ M : PadicAlgCl p, M ≠ 0 ∧ ∀ m, ‖P.coeff m‖ ≤ ‖M‖ := by
  by_cases h : P.support.Nonempty
  · obtain ⟨m0, hm0, hmax⟩ := P.support.exists_max_image (fun m => ‖P.coeff m‖) h
    refine ⟨P.coeff m0, MvPolynomial.mem_support_iff.mp hm0, fun m => ?_⟩
    by_cases hm : m ∈ P.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _
  · refine ⟨1, one_ne_zero, fun m => ?_⟩
    have hm : m ∉ P.support := fun hm => h ⟨m, hm⟩
    rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact norm_nonneg _

theorem w333385 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (b e t : PadicAlgCl p) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] P =
      algebraMap _ F (MvPolynomial.eval ![b, e, t] P) := by
  have h : ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] =
      algebraMap (PadicAlgCl p) F ∘ ![b, e, t] := by
    funext i
    fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_algebraMap_apply]
  congr 1

theorem w061730 {δ μ γ : Γ} (hμ : μ < 1) (h : δ ≤ max (μ * δ) γ) : δ ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total (μ * δ) γ with hm | hm
  · rw [max_eq_right hm] at h
    exact absurd h (not_le.mpr hlt)
  · rw [max_eq_left hm] at h
    have hδ : 0 < δ := lt_of_le_of_lt zero_le hlt
    exact absurd h (not_le.mpr (mul_lt_of_lt_one_left hδ hμ))

theorem w422115 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {a0 a1 e e' : F} {μ : Γ} (hμ : μ ≤ 1)
    (h0 : w a0 ≤ μ) (h1 : w a1 ≤ μ) (he : w e ≤ μ) (w681963 : w e' ≤ μ)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (w313712 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ) :
    w (MvPolynomial.aeval ![a0, a1, e] Φ - MvPolynomial.aeval ![a0, a1, e'] Φ) ≤
      μ * w (e - e') := by
  rw [w442762, w442762, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have w462571 : ∀ (a : F) (k : ℕ), w a ≤ μ → k ≠ 0 → w (a ^ k) ≤ μ := fun a k ha hk => by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le (ha.trans hμ) hk).trans ha
  have w194551 : ∀ (a : F) (k : ℕ), w a ≤ μ → w (a ^ k) ≤ 1 := fun a k ha => by
    rw [map_pow]
    exact pow_le_one' (ha.trans hμ) k
  have e1 : algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e] i ^ m i -
      algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e'] i ^ m i =
      algebraMap _ F (Φ.coeff m) * (a0 ^ m 0 * a1 ^ m 1) * (e ^ m 2 - e' ^ m 2) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e1, map_mul, map_mul]
  by_cases h2 : m 2 = 0
  · simp [h2]
  have hd := w731175 w (he.trans hμ) (w681963.trans hμ) le_rfl (m 2)
  by_cases w254759 : m 0 = 0 ∧ m 1 = 0
  · rw [w254759.1, w254759.2, pow_zero, pow_zero, mul_one, map_one, mul_one]
    by_cases h21 : m 2 = 1
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i
        · simp [w254759.1]
        · simp [w254759.2]
        · simp [h21]
      rw [h21, pow_one, pow_one]
      rw [hm]
      exact mul_le_mul' w313712 le_rfl
    · calc w (algebraMap _ F (Φ.coeff m)) * w (e ^ m 2 - e' ^ m 2) ≤ 1 * (μ * w (e - e')) :=
            mul_le_mul' (hint m) (w042661 w hμ he w681963 le_rfl _ (by omega))
        _ = μ * w (e - e') := one_mul _
  · have hA : w (a0 ^ m 0 * a1 ^ m 1) ≤ μ := by
      rw [map_mul]
      by_cases hm0 : m 0 = 0
      · have hm1 : m 1 ≠ 0 := fun h => w254759 ⟨hm0, h⟩
        calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ 1 * μ :=
              mul_le_mul' (w194551 a0 _ h0) (w462571 a1 _ h1 hm1)
          _ = μ := one_mul _
      · calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ μ * 1 :=
              mul_le_mul' (w462571 a0 _ h0 hm0) (w194551 a1 _ h1)
          _ = μ := mul_one _
    calc w (algebraMap _ F (Φ.coeff m)) * w (a0 ^ m 0 * a1 ^ m 1) * w (e ^ m 2 - e' ^ m 2) ≤
          1 * μ * w (e - e') := mul_le_mul' (mul_le_mul' (hint m) hA) hd
      _ = μ * w (e - e') := by rw [one_mul]

theorem w098187 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c b t : PadicAlgCl p} {u : Valuation F Γ} (hu : w240037 z η b u) (hb : w231743 c b)
    (hbt : u (η - algebraMap _ F t) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P -
      algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 := by
  obtain ⟨⟨hlg, w088828⟩, hzb, -⟩ := hu
  have hc1 : ∀ a : PadicAlgCl p, a ≠ 0 → u (algebraMap _ F a) = 1 := fun a ha =>
    w480587 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ha)) (hlg _)
      (w088828 a)
  have hcle : ∀ a : PadicAlgCl p, u (algebraMap _ F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hc1 a ha).le
  have w214720 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    rw [h] at hzb
    simp [w875373] at hzb
  have w163283 : u (z - algebraMap _ F b) < 1 :=
    w577093 w214720 (hlg _) (by rw [hzb]; norm_num)
  have hz : u z ≤ 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le w163283.le (hcle b))
  have hη : u η ≤ 1 := by
    have e : η = (η - algebraMap _ F t) + algebraMap _ F t := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hbt.le (hcle t))
  have hcz : u (algebraMap _ F c / z) ≤ 1 ∧
      u (algebraMap _ F c / z - algebraMap _ F (c / b)) < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have w055743 : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have w525928 : u z = 1 := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc1 b w055743]; exact w163283), hc1 b w055743]
    have w333658 : z ≠ 0 := fun h => by rw [h, map_zero] at w525928; exact zero_ne_one w525928
    have w021028 : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr w055743
    refine ⟨by rw [map_div₀, w525928, div_one]; exact hcle c, ?_⟩
    have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
        algebraMap _ F c * (algebraMap _ F b - z) / (z * algebraMap _ F b) := by
      rw [map_div₀]
      field_simp
    rw [e, map_div₀, map_mul, map_mul, w525928, hc1 b w055743, hc1 c hc0, Valuation.map_sub_swap]
    simpa using w163283
  have hx : ∀ i, u (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz, hcz.1, hη]
  have hy : ∀ i, u (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hcle _, hcle _, hcle _]
  have hxy : ∀ i, u (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      max (u (z - algebraMap _ F b)) (max (u (algebraMap _ F c / z - algebraMap _ F (c / b)))
        (u (η - algebraMap _ F t))) := by
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [← w333385]
  refine lt_of_le_of_lt (w186560 u hx hy hxy P (B := 1) fun m => hcle _) ?_
  rw [one_mul]
  exact max_lt w163283 (max_lt hcz.2 hbt)

theorem w373526 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {b t : PadicAlgCl p} {u : Valuation F Γ} (hu : w240037 z η b u)
    (hb : w231743 c b) (hbt : u (η - algebraMap _ F t) < 1) :
    MvPolynomial.eval ![b, c / b, t] Φ = t := by
  have h1 := w098187 hu hb hbt Φ
  rw [← hE.root] at h1
  by_contra w713276
  have hne' : MvPolynomial.eval ![b, c / b, t] Φ - t ≠ 0 := sub_ne_zero.mpr w713276
  have w573381 : u (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) = 1 :=
    w480587 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hne'))
      (hu.1.1 _) (hu.1.2 _)
  have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
      (η - algebraMap _ F t) - (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
    rw [map_sub]
    ring
  have h2 := Valuation.map_sub u (η - algebraMap _ F t)
    (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ))
  rw [← e, w573381] at h2
  exact absurd h2 (not_le.mpr (max_lt hbt h1))

theorem w915044 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {b t : PadicAlgCl p} (hb : w231743 c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 ∧
      ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ s, w668408 c b s → ‖s‖ < r →
        v b s (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < v b s (algebraMap _ F ε) := by
  refine ⟨w098187 (hu b hb) hb hbt P, ?_⟩
  intro ε hε
  have w912211 := w373526 hE (hu b hb) hb hbt
  obtain ⟨M, w646646, hM⟩ := w647364 P
  obtain ⟨C1, w381919, w505703⟩ : ∃ C1 : PadicAlgCl p, 1 ≤ ‖C1‖ ∧ ‖c / b ^ 2‖ ≤ ‖C1‖ := by
    by_cases h : ‖c / b ^ 2‖ ≤ 1
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨c / b ^ 2, (not_le.mp h).le, le_rfl⟩
  have w931902 : 0 < ‖M‖ := norm_pos_iff.mpr w646646
  have w458711 : 0 < ‖C1‖ := lt_of_lt_of_le one_pos w381919
  have w880922 : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hcb : ‖c / b‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have w055743 : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr w055743)).mpr (hb.2.resolve_left hc0)
  refine ⟨min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖), ?_, ?_⟩
  · apply lt_min (by positivity)
    split_ifs with w055743
    · exact one_pos
    · exact norm_pos_iff.mpr w055743
  intro s hs hsr
  obtain ⟨w088828, hlg, w685657, w027006⟩ := w573381 b s hs
  have hs0 : s ≠ 0 := hs.2.1
  have hs1 : ‖s‖ < 1 := hs.2.2.1
  have w211589 : ‖s‖ < ‖ε‖ / (‖M‖ * ‖C1‖) := lt_of_lt_of_le hsr (min_le_left _ _)
  have w740289 : ∀ a : PadicAlgCl p, ‖a‖ < 1 → v b s (algebraMap _ F a) < 1 := fun a ha => by
    have h := w951314 w088828 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have w257864 : ∀ a : PadicAlgCl p, ‖a‖ ≤ 1 → v b s (algebraMap _ F a) ≤ 1 := fun a ha => by
    have h := w159976 w088828 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hzb : v b s (z - algebraMap _ F b) = v b s (algebraMap _ F s) := by
    have hg := w685657 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at hg
    have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := (_root_.map_ne_zero _).mpr hs0
    have e : z - algebraMap _ F b =
        (z - algebraMap _ F b) / algebraMap _ F s * algebraMap _ F s := by
      field_simp
    rw [e, map_mul, hg, one_mul]
  have hsC : ‖s‖ ≤ ‖s * C1‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) w381919
  have w579870 : v b s (z - algebraMap _ F b) ≤ v b s (algebraMap _ F (s * C1)) := by
    rw [hzb]
    exact w159976 w088828 hlg hsC
  have hz : v b s z < 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (by rw [hzb]; exact w740289 s hs1) (w740289 b hb.1))
  have hc : v b s (algebraMap _ F c / z) < 1 ∧ v b s (algebraMap _ F c / z -
      algebraMap _ F (c / b)) ≤ v b s (algebraMap _ F (s * C1)) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have w055743 : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have w718680 : ‖s‖ < ‖b‖ := by
      have h : min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖) ≤ ‖b‖ := by
        simp only [w055743, ↓reduceIte]
        exact min_le_right _ _
      exact lt_of_lt_of_le hsr h
    have w525928 : v b s z = v b s (algebraMap _ F b) := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _
        (by rw [hzb]; exact w951314 w088828 hlg w718680)]
    have w842649 : v b s (algebraMap _ F b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr w055743)
    have w333658 : z ≠ 0 := by
      intro h
      rw [h, map_zero] at w525928
      exact w842649 w525928.symm
    have w021028 : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr w055743
    constructor
    · rw [map_div₀, w525928, ← map_div₀, ← map_div₀]
      exact w740289 _ hcb
    · have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
          algebraMap _ F (c / b ^ 2) * (algebraMap _ F b - z) * (algebraMap _ F b / z) := by
        rw [map_div₀, map_div₀, map_pow]
        field_simp
      rw [e, map_mul, map_mul, Valuation.map_sub_swap, hzb, map_div₀ (v b s), w525928,
        div_self w842649, mul_one, ← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
      apply w159976 w088828 hlg
      rw [norm_mul, norm_mul, mul_comm ‖c / b ^ 2‖]
      exact mul_le_mul_of_nonneg_left w505703 (norm_nonneg _)
  have w133111 : ∀ m, v b s (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => w257864 _ (hE.int m)
  have hy : ∀ i, v b s (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [(w740289 b hb.1).le, (w740289 _ hcb).le, (w740289 t ht).le]
  have w430726 : v b s (η - algebraMap _ F t) ≤ v b s (algebraMap _ F (s * C1)) := by
    obtain ⟨μ, hμ, h0, h1, he, w681963, w313712⟩ : ∃ μ : Γ, μ < 1 ∧ v b s z ≤ μ ∧
        v b s (algebraMap _ F c / z) ≤ μ ∧ v b s η ≤ μ ∧ v b s (algebraMap _ F t) ≤ μ ∧
        v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ :=
      ⟨max (max (v b s z) (v b s (algebraMap _ F c / z))) (max (v b s η)
        (max (v b s (algebraMap _ F t)) (v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
        max_lt (max_lt hz hc.1) (max_lt w027006 (max_lt (w740289 t ht) (w740289 _ hE.one))),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
    have hD1 := w422115 (v b s) hμ.le h0 h1 he w681963 Φ w133111 w313712
    have hx' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i) ≤ 1 := by
      intro i
      fin_cases i
      exacts [hz.le, hc.1.le, (w740289 t ht).le]
    have hxy' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i -
        ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
        v b s (algebraMap _ F (s * C1)) := by
      intro i
      fin_cases i
      · exact w579870
      · exact hc.2
      · show v b s (algebraMap _ F t - algebraMap _ F t) ≤ _
        rw [sub_self, map_zero]
        exact zero_le
    have w750152 := w186560 (v b s) hx' hy hxy' Φ (B := 1) w133111
    rw [w333385, w912211, one_mul] at w750152
    apply w061730 hμ
    have e : η - algebraMap _ F t = (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Φ -
        MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ) +
        (MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ -
          algebraMap _ F t) := by
      rw [← hE.root]
      ring
    exact le_trans (le_of_eq (congrArg (v b s) e))
      (le_trans (Valuation.map_add _ _ _) (max_le_max hD1 w750152))
  have hx : ∀ i, v b s (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz.le, hc.1.le, w027006.le]
  have hxy : ∀ i, v b s (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      v b s (algebraMap _ F (s * C1)) := by
    intro i
    fin_cases i
    exacts [w579870, hc.2, w430726]
  have hB : ∀ m, v b s (algebraMap _ F (P.coeff m)) ≤ v b s (algebraMap _ F M) := fun m =>
    w159976 w088828 hlg (hM m)
  rw [← w333385]
  refine lt_of_le_of_lt (w186560 (v b s) hx hy hxy P hB) ?_
  rw [← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
  apply w951314 w088828 hlg
  rw [norm_mul, norm_mul]
  have h := (lt_div_iff₀ (by positivity)).mp w211589
  calc ‖M‖ * (‖s‖ * ‖C1‖) = ‖s‖ * (‖M‖ * ‖C1‖) := by ring
    _ < ‖ε‖ := h


theorem w589253 {γ : Γ} (h0 : γ ≠ 0) (n : ℤ) : w875373 (γ ^ n) = n * w875373 γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← WithZero.coe_zpow]
  have h1 : w875373 ((x ^ n : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      -(ofLex (Multiplicative.toAdd (x ^ n))).2 := by
    unfold w875373
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  have h2 : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    unfold w875373
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rw [h1, h2, toAdd_zpow]
  change -(n • ofLex (Multiplicative.toAdd x)).2 = n * -(ofLex (Multiplicative.toAdd x)).2
  rw [Prod.smul_snd, smul_eq_mul]
  ring

theorem w179158 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u)
    {k : PadicAlgCl p} (hk : k ≠ 0) : u (algebraMap _ F k) = 1 := by
  have h0 : u (algebraMap _ F k) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hk
  exact w480587 h0 (hu.1 _) (hu.2 k)

theorem w405098 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w x < w y) : w (x / y) < 1 := by
  have hy : w y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.mpr hy)).mpr h

theorem w270453 {F : Type} [Field F] (Y P S p s : F) (hY : Y ≠ 0) (hS : S ≠ 0)
    (hp : p ≠ 0) (hs : s ≠ 0) :
    Y * P / S / (p / s * Y) - 1 = (1 + (P - p) / p) / (1 + (S - s) / s) - 1 := by
  congr 1
  rw [sub_div, sub_div, div_self hp, div_self hs, add_sub_cancel, add_sub_cancel]
  field_simp

theorem w789807 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F}
    (hX : w X < 1) (hY : w Y < 1) : w ((1 + X) / (1 + Y) - 1) < 1 := by
  have h1 : w (1 + Y) = 1 := Valuation.map_one_add_of_lt w hY
  have h0 : 1 + Y ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have he : (1 + X) / (1 + Y) - 1 = (X - Y) / (1 + Y) := by
    rw [div_sub_one h0]
    ring
  rw [he, map_div₀, h1, div_one]
  exact Valuation.map_sub_lt w hX hY

theorem w739233 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) {a : PadicAlgCl p} (ha : w231743 c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, w668408 c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ w875373 (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ w875373 (u a g)) - 1) < 1 := by
  obtain ⟨w618899, w068834, t, ht, hat⟩ := hu a ha
  obtain ⟨n, P, S, hP, hS, w566702⟩ := w563543 hE hu ha ht hat g hg
  obtain ⟨w577635, w403388⟩ := w915044 hE w573381 hu ha ht hat P
  obtain ⟨w240064, w970961⟩ := w915044 hE w573381 hu ha ht hat S
  set p0 := MvPolynomial.eval ![a, c / a, t] P with hp0
  set s0 := MvPolynomial.eval ![a, c / a, t] S with hs0
  set P' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P with hP'
  set S' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S with hS'
  set y := z - algebraMap _ F a with hy
  have hp1 : u a (algebraMap _ F p0) = 1 := w179158 w618899 hP
  have hs1 : u a (algebraMap _ F s0) = 1 := w179158 w618899 hS
  have hPa : u a P' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F p0) (y := P')
      (by rw [hp1]; exact w577635)
    rw [h, hp1]
  have w873088 : u a S' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F s0) (y := S')
      (by rw [hs1]; exact w240064)
    rw [h, hs1]
  have w003997 : u a y ≠ 0 := by
    intro h
    rw [h] at w068834
    simp [w875373] at w068834
  have hy0 : y ≠ 0 := fun h => w003997 (by rw [h, map_zero])
  have hS0 : S' ≠ 0 := fun h => by rw [h, map_zero] at w873088; exact zero_ne_one w873088
  have w675870 : algebraMap _ F p0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hP
  have hsF : algebraMap _ F s0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hS
  have hn : w875373 (u a g) = n := by
    rw [w566702, map_div₀, map_mul, map_zpow₀, hPa, w873088, mul_one, div_one,
      w589253 w003997, w068834, mul_one]
  rw [hn]
  have key : g / (algebraMap _ F (p0 / s0) * y ^ n) - 1 =
      (1 + (P' - algebraMap _ F p0) / algebraMap _ F p0) /
        (1 + (S' - algebraMap _ F s0) / algebraMap _ F s0) - 1 := by
    rw [w566702, map_div₀]
    exact w270453 _ _ _ _ _ (zpow_ne_zero n hy0) hS0 w675870 hsF
  obtain ⟨w190416, w518737, hP2⟩ := w403388 p0 hP
  obtain ⟨w810203, hrS, hS2⟩ := w970961 s0 hS
  refine ⟨p0 / s0, div_ne_zero hP hS, min w190416 w810203, lt_min w518737 hrS, ?_, ?_⟩
  · intro ρ hρ hρr
    rw [key]
    exact w789807 _
      (w405098 _ (hP2 ρ hρ (lt_of_lt_of_le hρr (min_le_left _ _))))
      (w405098 _ (hS2 ρ hρ (lt_of_lt_of_le hρr (min_le_right _ _))))
  · rw [key]
    exact w789807 _ (w405098 _ (by rw [hp1]; exact w577635))
      (w405098 _ (by rw [hs1]; exact w240064))

theorem w968792 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, (X : F[X])] Φ).coeff 1 =
      ∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Polynomial.algebraMap_apply, ← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : d 2 = 1
  · simp [h, mul_assoc]
  · simp [h, Ne.symm h]

theorem w090881 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (Q : (PadicAlgCl p)[X]) :
    MvPolynomial.aeval ![z, w, η]
      (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) Q) = aeval z Q := by
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![z, w, η]) (MvPolynomial.X 0) Q,
    MvPolynomial.aeval_X]
  rfl

theorem w090210 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) :
    (∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * (algebraMap _ F c / z) ^ d 1 else 0) ≠ 1 := by
  intro h
  have hz : z ≠ 0 := hE.free.ne_zero
  set N := ∑ d ∈ Φ.support, d 1 with hN
  have hle : ∀ d ∈ Φ.support, d 1 ≤ N := fun d hd =>
    Finset.single_le_sum (f := fun d : Fin 3 →₀ ℕ => d 1) (fun _ _ => Nat.zero_le _) hd
  set R : (PadicAlgCl p)[X] := ∑ d ∈ Φ.support, if d 2 = 1 then
    C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0 with hR
  have w184270 : aeval z R = z ^ N := by
    rw [← mul_one (z ^ N), ← h, Finset.mul_sum, hR, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hle d hd)
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, if_pos h2, hk, show d 0 + (d 1 + k) - d 1 = d 0 + k by omega]
      simp only [map_mul, aeval_C, map_pow, aeval_X, div_eq_mul_inv, pow_add]
      have w922698 : z ^ d 1 * (z ^ d 1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
      linear_combination (-algebraMap _ F (Φ.coeff d) * algebraMap _ F c ^ d 1 * z ^ d 0 *
        z ^ k) * w922698
    · rw [if_neg h2, if_neg h2, map_zero, mul_zero]
  have w266954 : R = X ^ N := by
    have := (transcendental_iff.mp hE.free) (R - X ^ N) (by simp [w184270])
    exact sub_eq_zero.mp this
  have hc : R.coeff N = (X ^ N : (PadicAlgCl p)[X]).coeff N := by rw [w266954]
  rw [hR, Polynomial.finsetSum_coeff, coeff_X_pow_self] at hc
  have hlt : ∀ d : Fin 3 →₀ ℕ, ‖(if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N‖ < 1 := by
    intro d
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, coeff_C_mul_X_pow]
      by_cases hN' : N = d 0 + N - d 1
      · rw [if_pos hN']
        by_cases hd : d ∈ Φ.support
        · have w254759 : d 0 = d 1 := by have := hle d hd; omega
          rw [norm_mul, norm_pow]
          rcases Nat.eq_zero_or_pos (d    1) with h1 | h1
          · have hds : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp [h2,   h1, w254759.trans h1]
            rw [h1, pow_zero, mul_one,    hds]
            exact hE.one
          · calc ‖Φ.coeff d‖ * ‖c‖ ^ d    1 ≤ 1 * ‖c‖ ^ d 1 := by
                  gcongr; exact hE.int    d
              _ < 1 := by
                  rw [one_mul]
                  exact pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne'
        · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, norm_zero]
          exact one_pos
      · rw [if_neg hN', norm_zero]; exact one_pos
    · rw [if_neg h2, coeff_zero, norm_zero]; exact one_pos
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le Φ.support
    (fun d : Fin 3 →₀ ℕ => (if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N)
  have := lt_of_le_of_lt hi (hlt i)
  rw [hc, norm_one] at this
  exact lt_irrefl _ this

theorem w241690 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (x y : F)
    (hx : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q)
    (hy : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) :
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x + y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) ∧
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x * y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) := by
  obtain ⟨A1, w413276, w146387, rfl⟩ := hx
  obtain ⟨A2, w565278, w376242, rfl⟩ := hy
  have h1 : aeval z w413276 ≠ 0 := fun h0 => w146387 ((transcendental_iff.mp hE.free) w413276 h0)
  have h2 : aeval z w565278 ≠ 0 := fun h0 => w376242 ((transcendental_iff.mp hE.free) w565278 h0)
  set w214124 : MvPolynomial (Fin 3) (PadicAlgCl p) := MvPolynomial.X 0
  refine ⟨⟨A1 * aeval w214124 w565278 + aeval w214124 w413276 * A2, w413276 * w565278,
    mul_ne_zero w146387 w376242, ?_⟩, ⟨A1 * A2, w413276 * w565278, mul_ne_zero w146387 w376242, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, w090881, w090881, map_mul,
      div_add_div _ _ h1 h2]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem w251113 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (g : F) :
    g ∈ Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} := by
  have hq : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [coeff_sub, coeff_X_one, w968792]
    exact sub_ne_zero.mpr (Ne.symm (w090210 hE))
  have w795580 := Polynomial.le_natDegree_of_ne_zero hq
  rw [hE.least] at w795580
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos w795580
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := IsAlgebraic.of_finite _ η
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  have hg : g ∈ (IntermediateField.adjoin (PadicAlgCl p)⟮z⟯ {η}).restrictScalars
      (PadicAlgCl p) := by
    rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, hE.gen]
    exact IntermediateField.mem_top
  exact hg

theorem w587106 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) (g : F) :
    ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      g = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q := by
  have hmem := w251113 hE g
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨MvPolynomial.X 2, 1, one_ne_zero, ?_⟩
    simp
  | algebraMap r =>
    obtain ⟨r1, s1, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp r.2
    by_cases hs : s1 = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [IntermediateField.algebraMap_apply, hrs, hs]
      simp
    · refine ⟨aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) r1, s1, hs, ?_⟩
      rw [w090881, IntermediateField.algebraMap_apply, hrs]
  | add x y _ _ hx hy => exact (w241690 hE x y hx hy).1
  | mul x y _ _ hx hy => exact (w241690 hE x y hx hy).2

def w902678 (r : ℝ) : Γ :=
  if r = 0 then 0 else
    WithZero.coe (Multiplicative.ofAdd (toLex ((Real.log r, (0 : ℤ)) : ℝ × ℤ)))

theorem w499775 {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    w902678 (r * s) = w902678 r * w902678 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [w902678]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [w902678]
  have h := (mul_pos hr' hs').ne'
  simp only [w902678, if_neg h, if_neg hr'.ne', if_neg hs'.ne', ← WithZero.coe_mul,
    ← ofAdd_add, Real.log_mul hr'.ne' hs'.ne']
  rfl

theorem w008612 {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    w902678 r ≤ w902678 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [w902678]
  have hs : 0 < s := hr'.trans_le h
  simp only [w902678, if_neg hr'.ne', if_neg hs.ne', WithZero.coe_le_coe,
    Multiplicative.ofAdd_le]
  refine Prod.Lex.toLex_le_toLex.mpr ?_
  rcases h.lt_or_eq with h | h
  · exact Or.inl (Real.log_lt_log hr' h)
  · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem w672121 : w902678 1 = 1 := by
  simp [w902678]
  rfl

theorem w125012 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (t : PadicAlgCl p) :
    w (algebraMap _ F t) = w902678 ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, w902678]
  have w713276 : w (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, _root_.map_ne_zero]; exact ht
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp w713276
  have h1 := hw.2.1 t
  have h2 := hw.1 (algebraMap _ F t)
  rw [← hm] at h1 h2 ⊢
  simp only [w553964, w875373, dif_neg (WithZero.coe_ne_zero), WithZero.unzero_coe] at h1 h2
  simp only [w902678, if_neg (norm_ne_zero_iff.mpr ht), WithZero.coe_inj]
  rw [← h1, ← ofAdd_toAdd m]
  congr 1
  apply (toLex.symm).injective
  ext
  · rfl
  · exact neg_eq_zero.mp h2

theorem w750148 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    w902678 (r ^ n) = w902678 r ^ n := by
  induction n with
  | zero => simpa using w672121
  | succ n ih => rw [pow_succ, w499775 (pow_nonneg hr n) hr, ih, pow_succ]

theorem w865095 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Q : MvPolynomial (Fin 3) K) (A B Y : F) :
    MvPolynomial.aeval ![A, B, Y] Q = ∑ m ∈ Q.support,
      algebraMap K F (Q.coeff m) * (A ^ m 0 * B ^ m 1 * Y ^ m 2) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [mul_assoc]

theorem w718480 {F : Type} [Field F] (w : Valuation F Γ) {A : F} {γ : Γ}
    (hA : w A ≤ γ) (hγ : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : w (A ^ n) ≤ γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Valuation.map_mul, Valuation.map_pow]
  calc w A ^ k * w A ≤ 1 * γ := mul_le_mul' (pow_le_one' (hA.trans hγ) _) hA
    _ = γ := one_mul γ

theorem w623897 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {β : Γ}
    (hY : w Y ≤ β) (hY' : w Y' ≤ β) (k : ℕ) :
    w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ w (Y - Y') * β ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Y ^ (k + 1 + 1) - Y' ^ (k + 1 + 1) =
        Y * (Y ^ (k + 1) - Y' ^ (k + 1)) + (Y - Y') * Y' ^ (k + 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_mul]
      calc w Y * w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ β * (w (Y - Y') * β ^ k) :=
            mul_le_mul' hY ih
        _ = w (Y - Y') * β ^ (k + 1) := by rw [pow_succ]; ac_rfl
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hY' _)

theorem w057666 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {γ : Γ}
    (hY : w Y ≤ γ) (hY' : w Y' ≤ γ) (hγ : γ ≤ 1) (k : ℕ) :
    w (Y ^ k - Y' ^ k) ≤ w (Y - Y') ∧ (2 ≤ k → w (Y ^ k - Y' ^ k) ≤ γ * w (Y - Y')) := by
  rcases k with _ | k
  · simp
  have h := w623897 w hY hY' k
  refine ⟨h.trans ?_, fun hk => h.trans ?_⟩
  · calc w (Y - Y') * γ ^ k ≤ w (Y - Y') * 1 := mul_le_mul' le_rfl (pow_le_one' hγ _)
      _ = _ := mul_one _
  · rw [mul_comm γ]
    have w369475 : γ ^ k ≤ γ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [pow_succ]
      calc γ ^ j * γ ≤ 1 * γ := mul_le_mul' (pow_le_one' hγ _) le_rfl
        _ = γ := one_mul γ
    exact mul_le_mul' le_rfl w369475

theorem w895606 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 1) :
    m = Finsupp.single 2 1 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem w071351 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 0) :
    m = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem w846361 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {β γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ β) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      β * w (Y - Y') := by
  rw [w865095, w865095, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul]
  refine mul_le_mul' (hQ m) ?_
  have hAB : w (A ^ m 0 * B ^ m 1) ≤ 1 := by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_one' (pow_le_one' (hA.trans hγ) _) (pow_le_one' (hB.trans hγ) _)
  calc w (A ^ m 0 * B ^ m 1) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * w (Y - Y') :=
        mul_le_mul' hAB (w057666 w hY hY' hγ _).1
    _ = _ := one_mul _

theorem w138966 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1)
    (w376242 : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      γ * w (Y - Y') := by
  rw [w865095, w865095, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow, Valuation.map_pow]
  have hs := w057666 w hY hY' hγ (m 2)
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · simp only [h0, h1, pow_zero, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · simp [h2]
        · have hm := w895606 m h0 h1 h2
          rw [h2, pow_one, pow_one, hm]
          exact mul_le_mul' w376242 le_rfl
      · calc w (algebraMap K F (Q.coeff m)) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * (γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (hs.2 h2)
          _ = _ := one_mul _
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact w718480 w hB hγ (by omega)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
          ≤ 1 * (1 * γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hs.1)
        _ = _ := by rw [one_mul, one_mul]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact w718480 w hA hγ (by omega)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
        ≤ 1 * (γ * 1 * w (Y - Y')) :=
          mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hs.1)
      _ = _ := by rw [one_mul, mul_one]

theorem w518556 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ 1)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1) (w307765 : w (algebraMap K F (Q.coeff 0)) ≤ γ)
    (w376242 : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q) ≤ max γ (w Y * w Y) := by
  rw [w865095]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    Valuation.map_pow, Valuation.map_pow]
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  have w722820 : w Y ^ m 2 ≤ 1 := pow_le_one' hY _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · rw [h0, h1, pow_zero, pow_zero, one_mul, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · rw [h2, pow_zero, mul_one, w071351 m h0 h1 h2]
          exact w307765.trans (le_max_left _ _)
        · rw [h2, pow_one, w895606 m h0 h1 h2]
          calc w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) * w Y ≤ γ * 1 :=
              mul_le_mul' w376242 hY
            _ ≤ _ := (mul_one γ).le.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
        rw [hk, pow_succ, pow_succ]
        calc w (algebraMap K F (Q.coeff m)) * (w Y ^ k * w Y * w Y) ≤ 1 * (1 * w Y * w Y) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' (pow_le_one' hY _) le_rfl) le_rfl)
          _ = _ := by rw [one_mul, one_mul]
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact w718480 w hB hγ (by omega)
      refine le_trans ?_ (le_max_left _ _)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
          ≤ 1 * (1 * γ * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') w722820)
        _ = _ := by rw [one_mul, one_mul, mul_one]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact w718480 w hA hγ (by omega)
    refine le_trans ?_ (le_max_left _ _)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
        ≤ 1 * (γ * 1 * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) w722820)
      _ = _ := by rw [one_mul, mul_one, mul_one]

theorem w802986 {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : z ≠ 0) (c : K) (y : F)
    (hy : y ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F)) :
    ∃ L : K[X], ∃ m : ℕ, (c = 0 → m = 0) ∧ y = aeval z L / z ^ m := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨X, 0, fun _ => rfl, by simp⟩
    · by_cases hc : c = 0
      · exact ⟨0, 0, fun _ => rfl, by simp [hc]⟩
      · exact ⟨C c, 1, fun h => (hc h).elim, by simp⟩
  | algebraMap t => exact ⟨C t, 0, fun _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, w066881, h2, rfl⟩ := hy
    refine ⟨L1 * X ^ w066881 + L2 * X ^ m1, m1 + w066881, fun h => by rw [h1 h, h2 h], ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, w066881, h2, rfl⟩ := hy
    refine ⟨L1 * L2, m1 + w066881, fun h => by rw [h1 h, h2 h], ?_⟩
    rw [map_mul, pow_add, div_mul_div_comm]

theorem w318215 {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subalgebra K F)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} (hA : A ∈ S) (hB : B ∈ S) (hY : Y ∈ S) :
    MvPolynomial.aeval ![A, B, Y] Q ∈ S := by
  have h : (MvPolynomial.aeval ![A, B, Y]).range ≤ S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  exact h (AlgHom.mem_range_self _ Q)

def w773876 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) : ℕ → F
  | 0 => 0
  | N + 1 => MvPolynomial.aeval ![z, algebraMap K F c / z, w773876 z c Φ N] Φ

theorem w791199 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) (N : ℕ) :
    w773876 z c Φ N ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F) := by
  induction N with
  | zero => exact Subalgebra.zero_mem _
  | succ N ih =>
    exact w318215 _ Φ (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) ih

theorem w230300 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (s : PadicAlgCl p) :
    1 ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) ∧
      w902678 ‖s‖ ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) := by
  have h := hw.2.2.1 (X + C s)
  simp only [map_add, aeval_X, aeval_C] at h
  rw [h]
  constructor
  · have h1 : (X + C s).coeff 1 ≠ 0 := by simp
    calc (1 : Γ) = w (algebraMap _ F ((X + C s).coeff 1)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h1)
  · by_cases hs : s = 0
    · simp [hs, w902678]
    · have h0 : (X + C s).coeff 0 ≠ 0 := by simp [hs]
      calc w902678 ‖s‖ = w (algebraMap       _ F ((X + C s).coeff 0)) := by
            simp [w125012 hw]
        _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h0)

theorem w514088 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hρ : ρ ≠ 0) :
    w z ≤ w902678 (max ‖a‖ ‖ρ‖) ∧ w902678 (max ‖a‖ ‖ρ‖) ≤ w z := by
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by rw [_root_.map_ne_zero]; exact hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have w857782 : w T = 1 := by
    have h := hw.2.2.1 X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one] at h
    exact h
  constructor
  · have e : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [w125012 hw]
      exact w008612 (norm_nonneg _) (le_max_left _ _)
    · rw [Valuation.map_mul, w857782, mul_one, w125012 hw]
      exact w008612 (norm_nonneg _) (le_max_right _ _)
  · have e : z = algebraMap _ F ρ * (T + algebraMap _ F (a / ρ)) := by
      rw [hT, map_div₀]; field_simp; ring
    have hg := w230300 hw (a / ρ)
    rw [e, Valuation.map_mul, w125012 hw]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h]
      calc w902678 ‖ρ‖ = w902678 ‖ρ‖ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' le_rfl hg.1
    · rw [max_eq_left h]
      have e2 : ‖a‖ = ‖ρ‖ * ‖a / ρ‖ := by
        rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hρ]
      rw [e2, w499775 (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul' le_rfl hg.2

theorem w230901 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) {a ρ : PadicAlgCl p}
    {w : Valuation F Γ} (hw : w360382 z η a ρ w) (ha : w668408 c a ρ) {r1 r2 μ : ℝ}
    (h1 : 0 ≤ r1) (hc : c = 0 ∨ ‖c‖ < r1) (hR1 : r1 ≤ max ‖a‖ ‖ρ‖) (w043364 : max ‖a‖ ‖ρ‖ ≤ r2)
    (hμ1 : μ < 1) (w592289 : r2 ≤ μ) (w104093 : ‖c‖ / r1 ≤ μ) (hμ0 : ‖Φ.coeff 0‖ ≤ μ)
    (w989617 : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ μ) :
    w z ≤ w902678 μ ∧ w (algebraMap _ F c / z) ≤ w902678 μ ∧
      w η ≤ w902678 μ ∧ (∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1) ∧
      w (algebraMap _ F (Φ.coeff 0)) ≤ w902678 μ ∧
      w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ w902678 μ := by
  have w591162 : w902678 μ ≤ 1 := by
    rw [← w672121]
    exact w008612 (le_trans (norm_nonneg _) hμ0) hμ1.le
  obtain ⟨hzu, w147078⟩ := w514088 hw ha.2.1
  have hz : w z ≤ w902678 μ :=
    hzu.trans (w008612 (le_max_of_le_left (norm_nonneg _)) (w043364.trans w592289))
  have hcz : w (algebraMap _ F c / z) ≤ w902678 μ := by
    rcases hc with hc | hc
    · simp [hc]
    have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hc
    have w417284 : w902678 r1 ≤ w z := (w008612 h1 hR1).trans w147078
    have w890859 : 0 < w902678 r1 := by
      simp only [w902678, if_neg hr1.ne']
      exact WithZero.zero_lt_coe _
    rw [Valuation.map_div, div_le_iff₀ (w890859.trans_le w417284), w125012 hw]
    have e : ‖c‖ = ‖c‖ / r1 * r1 := by field_simp
    rw [e, w499775 (div_nonneg (norm_nonneg _) h1) h1]
    exact mul_le_mul' (w008612 (div_nonneg (norm_nonneg _) h1) w104093) w417284
  have w133111 : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    rw [w125012 hw, ← w672121]
    exact w008612 (norm_nonneg _) (hE.int m)
  have w120671 : w (algebraMap _ F (Φ.coeff 0)) ≤ w902678 μ := by
    rw [w125012 hw]; exact w008612 (norm_nonneg _) hμ0
  have w533180 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ w902678 μ := by
    rw [w125012 hw]; exact w008612 (norm_nonneg _) w989617
  refine ⟨hz, hcz, ?_, w133111, w120671, w533180⟩
  have w387727 : w η < 1 := hw.2.2.2
  have h := w518556 w Φ w591162 hz hcz w387727.le w133111 w120671 w533180
  rw [← hE.root] at h
  by_contra hlt
  push_neg at hlt
  have w713276 : w η ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
  have h' : w η ≤ w η * w η := by
    rcases le_max_iff.mp h with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  have h'' : w η * w η < w η * 1 := mul_lt_mul_of_pos_left w387727 (zero_lt_iff.mpr w713276)
  rw [mul_one] at h''
  exact absurd (h'.trans_lt h'') (lt_irrefl _)


theorem w066115 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    w286220 z c v r1 r2 (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P) := by
  intro ε hε
  have w333658 : z ≠ 0 := hE.free.ne_zero
  set μ : ℝ := max (max ‖Φ.coeff 0‖ ‖Φ.coeff (Finsupp.single 2 1)‖) (max r2 (‖c‖ / r1))
    with hμ
  have hμ0 : 0 ≤ μ := le_max_of_le_left (le_max_of_le_left (norm_nonneg _))
  have hμ1 : μ < 1 := by
    refine max_lt (max_lt hE.zero hE.one) (max_lt h2 ?_)
    rcases hc with hc | hc
    · simp [hc]
    · exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hc)).mpr hc
  set γ := w902678 μ with hγ
  have w591162 : γ ≤ 1 := by
    rw [hγ, ← w672121]; exact w008612 hμ0 hμ1.le
  set w686899 : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖ with w222260
  have w266490 : 0 ≤ w686899 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have w906346 : ∀ m, ‖P.coeff m‖ ≤ w686899 := fun m => by
    by_cases hm : m ∈ P.support
    · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact w266490
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.mpr hε) (by linarith : (0 : ℝ) < w686899 + 1)) hμ1
  have w226095 : w686899 * μ ^ N ≤ ‖ε‖ := by
    have h3 := (lt_div_iff₀ (by linarith : (0 : ℝ) < w686899 + 1)).mp hN
    nlinarith [pow_nonneg hμ0 N]
  set S := Algebra.adjoin (PadicAlgCl p) ({z, algebraMap _ F c / z} : Set F)
  have hmem : MvPolynomial.aeval ![z, algebraMap _ F c / z, w773876 z c Φ N] P ∈ S :=
    w318215 S P (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (w791199 z c Φ N)
  obtain ⟨L, m, hm, hL⟩ := w802986 w333658 c _ hmem
  refine ⟨L, m, fun h => hm ?_, ?_⟩
  · rcases hc with hc | hc
    · exact hc
    · rw [h] at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  intro a ρ ha hR1 w043364
  have hw := w573381 a ρ ha
  obtain ⟨hz, hcz, hη, w133111, w120671, w533180⟩ := w230901 hE hw ha h1 hc hR1 w043364 hμ1
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have w571671 : ∀ n, v a ρ (w773876 z c Φ n) ≤ γ ∧
      v a ρ (η - w773876 z c Φ n) ≤ γ ^ n := by
    intro n
    induction n with
    | zero => simp only [w773876, Valuation.map_zero, sub_zero, pow_zero]
              exact ⟨zero_le', hw.2.2.2.le⟩
    | succ n ih =>
      constructor
      · refine (w518556 _ Φ w591162 hz hcz (ih.1.trans w591162) w133111 w120671 w533180).trans
          (max_le le_rfl ?_)
        calc v a ρ (w773876 z c Φ n) * v a ρ (w773876 z c Φ n) ≤ γ * 1 :=
            mul_le_mul' ih.1 (ih.1.trans w591162)
          _ = γ := mul_one γ
      · show v a ρ (η - MvPolynomial.aeval ![z, algebraMap _ F c / z,
          w773876 z c Φ n] Φ) ≤ γ ^ (n + 1)
        conv_lhs => rw [hE.root]
        refine (w138966 _ Φ w591162 hz hcz hη ih.1 w133111 w533180).trans ?_
        rw [pow_succ, mul_comm (γ ^ n)]
        exact mul_le_mul' le_rfl ih.2
  rw [← hL]
  have hP : ∀ m, v a ρ (algebraMap _ F (P.coeff m)) ≤ w902678 w686899 := fun m => by
    rw [w125012 hw]; exact w008612 (norm_nonneg _) (w906346 m)
  calc _ ≤ w902678 w686899 * v a ρ (η - w773876 z c Φ N) :=
        w846361 _ P w591162 hz hcz hη (w571671 N).1 hP
    _ ≤ w902678 w686899 * γ ^ N := mul_le_mul' le_rfl (w571671 N).2
    _ = w902678 (w686899 * μ ^ N) := by
        rw [w499775 w266490 (pow_nonneg hμ0 N), w750148 hμ0]
    _ ≤ w902678 ‖ε‖ := w008612 (mul_nonneg w266490 (pow_nonneg hμ0 N)) w226095
    _ = v a ρ (algebraMap _ F ε) := (w125012 hw ε).symm

theorem w762789 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0)
    (h2 : w875373 δ = 0) : γ ≤ δ ↔ w553964 γ ≤ w553964 δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have w246520 : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [w553964]
  have w331628 : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [w553964]
  have w224943 : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [w875373]
  have w529526 : w875373 (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [w875373]
  rw [w224943, neg_eq_zero] at h1
  rw [w529526, neg_eq_zero] at h2
  rw [w246520, w331628, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h1, h2]⟩

theorem w788165 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0)
    (hl : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) (s t : PadicAlgCl p) :
    w (algebraMap _ F s) ≤ w (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  have hs' : w (algebraMap _ F s) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le) hs'
    · intro h
      exact absurd (norm_le_zero_iff.mp h) hs
  have ht' : w (algebraMap _ F t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  rw [w762789 hs' ht' (h0 _) (h0 _), hl, hl,
    Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]

theorem w487571 {p : ℕ} [Fact p.Prime] (s t : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖s‖ ‖t‖ := by
  by_cases h : ‖s‖ ≤ ‖t‖
  · exact ⟨t, (max_eq_right h).symm⟩
  · exact ⟨s, (max_eq_left (le_of_not_ge h)).symm⟩

theorem w978472 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (s t : PadicAlgCl p) :
    w (algebraMap _ F s + algebraMap _ F t * ((z - algebraMap _ F a) / algebraMap _ F ρ)) =
      max (w (algebraMap _ F s)) (w (algebraMap _ F t)) := by
  have h := hw.2.2.1 (C s + C t * X)
  simp only [map_add, map_mul, aeval_C, aeval_X] at h
  rw [h]
  have hc : ∀ n, (C s + C t * X).coeff n = (if n = 0 then s else 0) + if n = 1 then t else 0 := by
    intro n
    rw [coeff_add, coeff_C, coeff_C_mul_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [Polynomial.mem_support_iff, hc] at hn
    rw [hc]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp at hn
  · apply max_le
    · by_cases hs : s = 0
      · simp [hs]
      · have h0 : (0 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using hs
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h0
        simpa [hc] using this
    · by_cases ht : t = 0
      · simp [ht]
      · have h1 : (1 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using ht
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h1
        simpa [hc] using this

theorem w794942 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hρ : ρ ≠ 0) (γ : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖a - γ‖ ‖ρ‖ ∧
      w (z - algebraMap _ F γ) = w (algebraMap _ F u) := by
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have he : z - algebraMap _ F γ = algebraMap _ F (a - γ) +
      algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    rw [map_sub]
    field_simp
    ring
  obtain ⟨u, hu⟩ := w487571 (a - γ) ρ
  refine ⟨u, hu, ?_⟩
  rw [he, w978472 hw]
  have vle := w788165 hw.1 hw.2.1
  apply le_antisymm
  · apply max_le
    · rw [vle, hu]; exact le_max_left _ _
    · rw [vle, hu]; exact le_max_right _ _
  · rcases le_total ‖a - γ‖ ‖ρ‖ with h | h
    · exact le_max_of_le_right (by rw [vle, hu, max_eq_right h])
    · exact le_max_of_le_left (by rw [vle, hu, max_eq_left h])

theorem w085224 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hρ : ρ ≠ 0) :
    ∃ s : PadicAlgCl p, ‖s‖ = max ‖a‖ ‖ρ‖ ∧ w z = w (algebraMap _ F s) := by
  obtain ⟨s, hs, h⟩ := w794942 hw hρ 0
  exact ⟨s, by simpa using hs, by simpa using h⟩

theorem w624716 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z : F) (L : (PadicAlgCl p)[X]) :
    ∃ M : PadicAlgCl p, ∀ w : Valuation F Γ, (∀ g, w875373 (w g) = 0) →
      (∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) → w z ≤ 1 →
        w (aeval z L) ≤ w (algebraMap _ F M) := by
  induction L using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨w064955, h1⟩ := hP
    obtain ⟨M2, h2⟩ := hQ
    obtain ⟨M, hM⟩ := w487571 w064955 M2
    refine ⟨M, fun w h0 hl hz => ?_⟩
    have vle := w788165 h0 hl
    rw [map_add]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact (h1 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_left _ _))
    · exact (h2 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_right _ _))
  | monomial n t =>
    refine ⟨t, fun w h0 hl hz => ?_⟩
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hz n)

theorem w768973 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : w286220 z c v r1 r2 x) :
    ∃ C : PadicAlgCl p, 1 ≤ ‖C‖ ∧ ∀ a ρ, w668408 c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ x ≤ v a ρ (algebraMap _ F C) := by
  obtain ⟨L, m, hm, hL⟩ := hx 1 one_ne_zero
  obtain ⟨M, hM⟩ := w624716 z L
  obtain ⟨s0, hs0, w656443⟩ : ∃ s0 : PadicAlgCl p, s0 ≠ 0 ∧ (m ≠ 0 → ‖s0‖ ≤ r1) := by
    by_cases hm0 : m = 0
    · exact ⟨1, one_ne_zero, fun h => absurd hm0 h⟩
    · have hr1 : 0 < r1 := lt_of_le_of_ne h1 (fun h => hm0 (hm h.symm))
      obtain ⟨s0, hs, hs'⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr1
      exact ⟨s0, norm_pos_iff.mp hs, fun _ => hs'.le⟩
  obtain ⟨C, hC⟩ := w487571 (M * s0⁻¹ ^ m) 1
  refine ⟨C, by rw [hC, norm_one]; exact le_max_right _ _, fun a ρ ha hr1 w367731 => ?_⟩
  have hw := w573381 a ρ ha
  have vle := w788165 hw.1 hw.2.1
  obtain ⟨s, hs, hz⟩ := w085224 hw ha.2.1
  have w922698 : v a ρ z ≤ 1 := by
    have w860464 : (1 : Γ) = v a ρ (algebraMap (PadicAlgCl p) F 1) := by simp
    rw [hz, w860464, vle, hs, norm_one]
    linarith
  have hA : v a ρ (aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F (M * s0⁻¹ ^ m)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    simp only [map_mul, map_pow]
    refine mul_le_mul' (hM _ hw.1 hw.2.1 w922698) ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply pow_le_pow_left'
      have hzi : v a ρ z⁻¹ = v a ρ (algebraMap _ F s⁻¹) := by
        rw [Valuation.map_inv, hz, map_inv₀, Valuation.map_inv]
      rw [hzi, vle, norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hs0) ((w656443 hm0).trans (hs ▸ hr1))
  calc v a ρ x = v a ρ ((x - aeval z L / z ^ m) + aeval z L / z ^ m) := by rw [sub_add_cancel]
    _ ≤ max (v a ρ (x - aeval z L / z ^ m)) (v a ρ (aeval z L / z ^ m)) :=
        Valuation.map_add _ _ _
    _ ≤ v a ρ (algebraMap _ F C) := by
        refine max_le ((hL a ρ ha hr1 w367731).trans ((vle _ _).mpr ?_))
          (hA.trans ((vle _ _).mpr ?_))
        · rw [hC]; exact le_max_right _ _
        · rw [hC]; exact le_max_left _ _

theorem w469469 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} {x : F}
    (h : ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ y, w286220 z c v r1 r2 y ∧ ∀ a ρ, w668408 c a ρ →
      r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → v a ρ (x - y) ≤ v a ρ (algebraMap _ F ε)) :
    w286220 z c v r1 r2 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h ε hε
  obtain ⟨L, m, hm, hL⟩ := hy ε hε
  refine ⟨L, m, hm, fun a ρ ha h1 h2 => ?_⟩
  have : x - aeval z L / z ^ m = (x - y) + (y - aeval z L / z ^ m) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hxy a ρ ha h1 h2) (hL a ρ ha h1 h2))

theorem w314269 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (t : PadicAlgCl p) :
    w286220 z c v r1 r2 (algebraMap _ F t) := by
  intro ε _
  refine ⟨C t, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem w737941 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} :
    w286220 z c v r1 r2 z := by
  intro ε _
  refine ⟨X, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem w391375 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hr : 0 < r1) :
    w286220 z c v r1 r2 z⁻¹ := by
  intro ε _
  refine ⟨1, 1, fun h => absurd h hr.ne', fun a ρ _ _ _ => ?_⟩
  simp

theorem w853898 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hz : z ≠ 0) {x y : F}
    (hx : w286220 z c v r1 r2 x) (hy : w286220 z c v r1 r2 y) :
    w286220 z c v r1 r2 (x + y) := by
  intro ε hε
  obtain ⟨L1, m1, hm1, h1⟩ := hx ε hε
  obtain ⟨L2, w066881, w304552, h2⟩ := hy ε hε
  refine ⟨L1 * X ^ w066881 + L2 * X ^ m1, m1 + w066881, fun h => by rw [hm1 h, w304552 h],
    fun a ρ ha hr1 w367731 => ?_⟩
  have : x + y - aeval z (L1 * X ^ w066881 + L2 * X ^ m1) / z ^ (m1 + w066881) =
      (x - aeval z L1 / z ^ m1) + (y - aeval z L2 / z ^ w066881) := by
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (h1 a ρ ha hr1 w367731) (h2 a ρ ha hr1 w367731))

theorem w825425 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x y : F} (hx : w286220 z c v r1 r2 x)
    (hy : w286220 z c v r1 r2 y) : w286220 z c v r1 r2 (x * y) := by
  intro ε hε
  obtain ⟨w632472, w436390, w660189⟩ := w768973 w573381 h1 h2 hx
  obtain ⟨w142759, w756511, w099918⟩ := w768973 w573381 h1 h2 hy
  obtain ⟨e, he0, he1, w741042⟩ : ∃ e : PadicAlgCl p, e ≠ 0 ∧ ‖e‖ ≤ 1 ∧ ‖e‖ ≤ ‖ε‖ := by
    by_cases h : ‖ε‖ ≤ 1
    · exact ⟨ε, hε, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, by rw [norm_one], by rw [norm_one]; exact le_of_not_ge h⟩
  have w875584 : 0 < ‖w632472‖ := by linarith
  have w666929 : 0 < ‖w142759‖ := by linarith
  have w522544 : e / (w632472 * w142759) ≠ 0 :=
    div_ne_zero he0 (mul_ne_zero (norm_pos_iff.mp w875584) (norm_pos_iff.mp w666929))
  have w051294 : ‖e / (w632472 * w142759)‖ = ‖e‖ / (‖w632472‖ * ‖w142759‖) := by rw [norm_div, norm_mul]
  have w479870 : ‖e / (w632472 * w142759)‖ ≤ ‖w142759‖ := by
    rw [w051294, div_le_iff₀ (mul_pos w875584 w666929)]
    exact he1.trans (one_le_mul_of_one_le_of_one_le w756511
      (one_le_mul_of_one_le_of_one_le w436390 w756511))
  have w319412 : ‖w632472 * (e / (w632472 * w142759))‖ ≤ ‖ε‖ := by
    rw [norm_mul, w051294]
    calc ‖w632472‖ * (‖e‖ / (‖w632472‖ * ‖w142759‖)) = ‖e‖ / ‖w142759‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) w756511
      _ ≤ ‖ε‖ := w741042
  have w689329 : ‖e / (w632472 * w142759) * w142759‖ ≤ ‖ε‖ := by
    rw [norm_mul, w051294]
    calc ‖e‖ / (‖w632472‖ * ‖w142759‖) * ‖w142759‖ = ‖e‖ / ‖w632472‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) w436390
      _ ≤ ‖ε‖ := w741042
  obtain ⟨L1, m1, hm1, w831488⟩ := hx (e / (w632472 * w142759)) w522544
  obtain ⟨L2, w066881, w304552, hL2⟩ := hy (e / (w632472 * w142759)) w522544
  refine ⟨L1 * L2, m1 + w066881, fun h => by rw [hm1 h, w304552 h], fun a ρ ha hr1 w367731 => ?_⟩
  have hw := w573381 a ρ ha
  have vle := w788165 hw.1 hw.2.1
  have hAB : aeval z (L1 * L2) / z ^ (m1 + w066881) =
      (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ w066881) := by
    rw [map_mul, pow_add, mul_div_mul_comm]
  have hB : v a ρ (aeval z L2 / z ^ w066881) ≤ v a ρ (algebraMap _ F w142759) := by
    have : aeval z L2 / z ^ w066881 = y - (y - aeval z L2 / z ^ w066881) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le (w099918 a ρ ha hr1 w367731)
      ((hL2 a ρ ha hr1 w367731).trans ((vle _ _).mpr w479870)))
  rw [hAB, show x * y - (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ w066881) =
    x * (y - aeval z L2 / z ^ w066881) + (x - aeval z L1 / z ^ m1) * (aeval z L2 / z ^ w066881) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    refine (mul_le_mul' (w660189 a ρ ha hr1 w367731) (hL2 a ρ ha hr1 w367731)).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (w632472 * (e / (w632472 * w142759))))).trans_le
      ((vle _ _).mpr w319412)
    simp only [map_mul]
  · rw [map_mul]
    refine (mul_le_mul' (w831488 a ρ ha hr1 w367731) hB).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (e / (w632472 * w142759) * w142759))).trans_le
      ((vle _ _).mpr w689329)
    simp only [map_mul]

theorem w153478 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : w286220 z c v r1 r2 x) (n : ℕ) :
    w286220 z c v r1 r2 (x ^ n) := by
  induction n with
  | zero => simpa using w314269 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 1
  | succ n ih => rw [pow_succ]; exact w825425 w573381 h1 h2 ih hx

theorem w013199 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : ‖γ‖ < r1) :
    w286220 z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hγ
  have w333658 : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have w818650 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have w759487 : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1) =
      algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ - z⁻¹ =
          algebraMap _ F γ * z⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_sub_inv w818650 w333658, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih, map_pow]
      linear_combination (algebraMap _ F γ ^ N * z⁻¹ ^ N) * key
  apply w469469
  intro ε hε
  have hq : ‖γ‖ / r1 < 1 := (div_lt_one hr1).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hr1) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1), ?_,
    fun a ρ ha w701365 w199058 => ?_⟩
  · apply Finset.sum_induction _ (w286220 z c v r1 r2)
    · intro x y hx hy
      exact w853898 w333658 hx hy
    · simpa using w314269 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact w825425 w573381 h1 h2 (w314269 _)
        (w153478 w573381 h1 h2 (w391375 hr1) _)
  · have hw := w573381 a ρ ha
    have vle := w788165 hw.1 hw.2.1
    obtain ⟨s, hs, w483633⟩ := w085224 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := w794942 hw ha.2.1 γ
    have key : max ‖a - γ‖ ‖ρ‖ = max ‖a‖ ‖ρ‖ := by
      rcases lt_or_ge ‖γ‖ ‖a‖ with h | h
      · have : ‖a - γ‖ = ‖a‖ := by
          rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [norm_neg]; exact ne_of_gt h), norm_neg, max_eq_left h.le]
        rw [this]
      · have hle : ‖a - γ‖ ≤ ‖γ‖ := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [norm_neg]; exact max_le h le_rfl)
        have hρ : ‖γ‖ < ‖ρ‖ := by
          rcases le_total ‖a‖ ‖ρ‖ with h' | h'
          · rw [max_eq_right h'] at w701365
            linarith
          · rw [max_eq_left h'] at w701365
            linarith
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [w759487 N]
    have w107972 : v a ρ (algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (γ ^ N * s⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, w483633, hvu]
    rw [w107972, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hs, hu, key]
    have w157310 : 0 < max ‖a‖ ‖ρ‖ := lt_of_lt_of_le hr1 w701365
    calc ‖γ‖ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ≤ ‖γ‖ ^ N * r1⁻¹ ^ N * r1⁻¹ := by
          gcongr
      _ = (‖γ‖ / r1) ^ N / r1 := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hr1]; exact hN.le

theorem w336963 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h12 : r1 ≤ r2) (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : r2 < ‖γ‖) :
    w286220 z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have w528902 : 0 < ‖γ‖ := by linarith
  have w649180 : γ ≠ 0 := norm_pos_iff.mp w528902
  have w333658 : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have w818650 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have w655507 : algebraMap (PadicAlgCl p) F γ ≠ 0 := (_root_.map_ne_zero _).mpr w649180
  have w759487 : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k =
      z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ + (algebraMap _ F γ)⁻¹ =
          z * (algebraMap _ F γ)⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_add_inv w818650 w655507, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      simp only [map_neg, map_pow, map_inv₀]
      linear_combination (z ^ N * (algebraMap _ F γ)⁻¹ ^ N) * key
  apply w469469
  intro ε hε
  have hq : r2 / ‖γ‖ < 1 := (div_lt_one w528902).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) w528902) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k, ?_,
    fun a ρ ha w701365 w199058 => ?_⟩
  · apply Finset.sum_induction _ (w286220 z c v r1 r2)
    · intro x y hx hy
      exact w853898 w333658 hx hy
    · simpa using w314269 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact w825425 w573381 h1 h2 (w314269 _)
        (w153478 w573381 h1 h2 w737941 _)
  · have hw := w573381 a ρ ha
    have vle := w788165 hw.1 hw.2.1
    obtain ⟨s, hs, w483633⟩ := w085224 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := w794942 hw ha.2.1 γ
    have ha' : ‖a‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_left _ _).trans w199058) hγ
    have w694965 : ‖ρ‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_right _ _).trans w199058) hγ
    have key : max ‖a - γ‖ ‖ρ‖ = ‖γ‖ := by
      have : ‖a - γ‖ = ‖γ‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact ne_of_lt ha'), norm_neg, max_eq_right ha'.le]
      rw [this, max_eq_left w694965.le]
    rw [w759487 N]
    have w107972 : v a ρ (z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (s ^ N * γ⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, w483633, hvu]
    rw [w107972, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hu, key]
    calc ‖s‖ ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ ≤ r2 ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ := by
          gcongr
          rw [hs]
          exact w199058
      _ = (r2 / ‖γ‖) ^ N / ‖γ‖ := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ w528902]; exact hN.le

theorem w243974 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) :
    (∀ t : PadicAlgCl p, w286220 z c v r1 r2 (algebraMap _ F t)) ∧ w286220 z c v r1 r2 z ∧
    (0 < r1 → w286220 z c v r1 r2 z⁻¹) ∧
    (∀ γ : PadicAlgCl p, ‖γ‖ < r1 ∨ r2 < ‖γ‖ → w286220 z c v r1 r2 (z - algebraMap _ F γ)⁻¹) ∧
    (∀ x y : F, w286220 z c v r1 r2 x → w286220 z c v r1 r2 y → w286220 z c v r1 r2 (x + y)) ∧
    ∀ x y : F, w286220 z c v r1 r2 x → w286220 z c v r1 r2 y → w286220 z c v r1 r2 (x * y) := by
  have w333658 : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  refine ⟨fun t => w314269 t, w737941, fun hr => w391375 hr,
    fun γ hγ => ?_, fun x y hx hy => w853898 w333658 hx hy,
    fun x y hx hy => w825425 w573381 h1 h2 hx hy⟩
  rcases hγ with hγ | hγ
  · exact w013199 hE w573381 h1 h2 γ hγ
  · exact w336963 hE w573381 h1 h12 h2 γ hγ

theorem w926791 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w553964 γ ≤ w553964 δ)
    (h2 : w875373 γ = 0) (h3 : w875373 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have w246520 : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have w331628 : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [w553964]
  have w224943 : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  have w529526 : w875373 (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [w875373]
  rw [w246520, w331628] at h1
  rw [w224943, neg_eq_zero] at h2
  rw [w529526, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem w725029 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, w875373 (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, w875373 (w' g) = 0)
    (w785386 : ∀ t : PadicAlgCl p, w553964 (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply w926791 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, w785386]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem w264124 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a s w) (hs : s ≠ 0) (L : (PadicAlgCl p)[X]) :
    w (aeval z L) = ((taylor a L).comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (((taylor a L).comp (C s * X)).coeff n)) := by
  have hs' : algebraMap _ F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have key : aeval ((z - algebraMap _ F a) / algebraMap _ F s) ((taylor a L).comp (C s * X)) =
      aeval z L := by
    rw [Polynomial.aeval_comp, taylor_apply, Polynomial.aeval_comp]
    congr 1
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring_nf
  rw [← key, hw.2.2.1]

theorem w090168 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a σ ρ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : w360382 z η a σ w) (hw' : w360382 z η a ρ w') (hσ : σ ≠ 0) (hρ : ρ ≠ 0)
    (h : ‖σ‖ ≤ ‖ρ‖) (L : (PadicAlgCl p)[X]) : w (aeval z L) ≤ w' (aeval z L) := by
  rw [w264124 hw hσ, w264124 hw' hρ]
  apply Finset.sup_le
  intro n hn
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff] at hn
  have hT : (taylor a L).coeff n ≠ 0 := left_ne_zero_of_mul hn
  have hn' : n ∈ ((taylor a L).comp (C ρ * X)).support := by
    rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
    exact mul_ne_zero hT (pow_ne_zero _ hρ)
  refine le_trans ?_ (Finset.le_sup hn')
  apply w725029 hw.1 hw.2.1 hw'.1 hw'.2.1
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)

theorem w565196 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a s w) (hs : s ≠ 0) (ha : a ≠ 0) (h : ‖s‖ ≤ ‖a‖) :
    w z = w (algebraMap _ F a) := by
  have e := w264124 hw hs X
  rw [aeval_X] at e
  rw [e]
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    apply w725029 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    rcases n with _ | _ | n
    · simp
    · simpa using h
    · simp [coeff_X]
  · have h0 : 0 ∈ ((taylor a (X : (PadicAlgCl p)[X])).comp (C s * X)).support := by
      rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff, taylor_X]
      simpa using ha
    refine le_trans ?_ (Finset.le_sup h0)
    apply w725029 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    simp

theorem w423113 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (L : (PadicAlgCl p)[X]) (m : ℕ) {a σ ρ : PadicAlgCl p} (hσ : w668408 c a σ) (hρ : w668408 c a ρ)
    (w322423 : ‖σ‖ ≤ ‖ρ‖) (hm : m = 0 ∨ ‖ρ‖ ≤ ‖a‖) :
    v a σ (aeval z L / z ^ m) ≤ v a ρ (aeval z L / z ^ m) := by
  have w732630 : σ ≠ 0 := hσ.2.1
  have w401770 : ρ ≠ 0 := hρ.2.1
  have w440177 := w573381 a σ hσ
  have w409265 := w573381 a ρ hρ
  have hL := w090168 w440177 w409265 w732630 w401770 w322423 L
  have hz : v a σ (z ^ m) = v a ρ (z ^ m) := by
    rcases hm with rfl | hm
    · simp
    have ha : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hm
      exact w401770 (norm_le_zero_iff.mp hm)
    rw [map_pow, map_pow, w565196 w440177 w732630 ha (w322423.trans hm),
      w565196 w409265 w401770 ha hm]
    congr 1
    exact le_antisymm (w725029 w440177.1 w440177.2.1 w409265.1 w409265.2.1 le_rfl)
      (w725029 w409265.1 w409265.2.1 w440177.1 w440177.2.1 le_rfl)
  rw [map_div₀, map_div₀, hz, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hL _

theorem w390525 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0)
    (w278936 : w875373 γ' = 0) : γ ≤ γ' ↔ w553964 γ ≤ w553964 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  have hl : ∀ x : Multiplicative (ℝ ×ₗ ℤ), w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    intro x
    simp [w553964]
  have ho : ∀ x : Multiplicative (ℝ ×ₗ ℤ), w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    intro x
    simp [w875373]
  rw [ho, neg_eq_zero] at w088828 w278936
  rw [hl, hl, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp [w088828, w278936]⟩

theorem w682394 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0)
    (w278936 : w875373 γ' = 0) (hl : w553964 γ = w553964 γ') : γ = γ' :=
  le_antisymm ((w390525 h0 w918091 w088828 w278936).2 hl.le)
    ((w390525 w918091 h0 w278936 w088828).2 hl.ge)

theorem w815596 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (w088828 : ∀ g, w875373 (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) (t t' : PadicAlgCl p) :
    ‖t‖ ≤ ‖t'‖ ↔ w (algebraMap _ F t) ≤ w (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, norm_zero, map_zero, map_zero]
    exact iff_of_true (norm_nonneg _) zero_le'
  have hw : w (algebraMap _ F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases ht' : t' = 0
  · rw [ht', norm_zero, map_zero, map_zero]
    exact iff_of_false (not_le.mpr (norm_pos_iff.mpr ht)) (not_le.mpr (zero_lt_iff.mpr hw))
  rw [w390525 hw ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht'))
    (w088828 _) (w088828 _), hlg, hlg]
  exact (Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')).symm

theorem w490830 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (hρ : ρ ≠ 0) (β : PadicAlgCl p) :
    w (algebraMap _ F ρ) ≤ w (z - algebraMap _ F β) ∧
      w (algebraMap _ F (a - β)) ≤ w (z - algebraMap _ F β) := by
  have e := hw.2.2.1 (C ρ * X + C (a - β))
  have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) (C ρ * X + C (a - β)) =
      z - algebraMap _ F β := by
    have h2 : algebraMap (PadicAlgCl p) F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) =
        z - algebraMap _ F a := by
      field_simp
    rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, h2, map_sub]
    ring
  rw [h] at e
  rw [e]
  constructor
  · have hm : 1 ∈ (C ρ * X + C (a - β)).support := by
      rw [Polynomial.mem_support_iff]
      simp [hρ]
    have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
    simpa using this
  · by_cases hab : a - β = 0
    · rw [hab, map_zero, map_zero]
      exact zero_le'
    · have hm : 0 ∈ (C ρ * X + C (a - β)).support := by
        rw [Polynomial.mem_support_iff]
        simp [hab]
      have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
      simpa using this

theorem w669803 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {w : Valuation F Γ} (hz : w z ≤ 1)
    (hc : ∀ t : PadicAlgCl p, w (algebraMap _ F t) ≤ 1) (M : (PadicAlgCl p)[X]) :
    w (aeval z M) ≤ 1 := by
  refine Polynomial.induction_on M ?_ ?_ ?_
  · intro a
    rw [aeval_C]
    exact hc a
  · intro P Q hP hQ
    rw [map_add]
    exact (w.map_add _ _).trans (max_le hP hQ)
  · intro n a h
    have e : aeval z (C a * X ^ (n + 1)) = aeval z (C a * X ^ n) * z := by
      simp [pow_succ, mul_assoc]
    rw [e, map_mul]
    calc _ ≤ (1 : Γ) * 1 := mul_le_mul' h hz
      _ = 1 := one_mul 1

theorem w589709 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : z ≠ 0) (β : PadicAlgCl p) (L : (PadicAlgCl p)[X])
    (m : ℕ) (hm : β ≠ 0 ∨ m = 0) :
    ∃ M : (PadicAlgCl p)[X], ∃ t : PadicAlgCl p, t = L.eval β / β ^ m ∧
      (z - algebraMap _ F β) * (aeval z M / z ^ m) = aeval z L / z ^ m - algebraMap _ F t := by
  have hb : β ^ m ≠ 0 := by
    rcases hm with h | h
    · exact pow_ne_zero _ h
    · rw [h, pow_zero]
      exact one_ne_zero
  have w432456 : (L - C (L.eval β / β ^ m) * X ^ m).IsRoot β := by
    simp [IsRoot, hb]
  refine ⟨(L - C (L.eval β / β ^ m) * X ^ m) /ₘ (X - C β), L.eval β / β ^ m, rfl, ?_⟩
  have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr w432456)
  rw [map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_C, aeval_C, map_pow, aeval_X] at e
  rw [← mul_div_assoc, e, sub_div, mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]

theorem w257438 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) (L : (PadicAlgCl p)[X]) (m : ℕ)
    {r2 : ℝ} (h2 : r2 < 1) {a ρ : PadicAlgCl p} (hρ : w668408 c a ρ) (w367731 : max ‖a‖ ‖ρ‖ ≤ r2) :
    ∃ s, w668408 c 0 s ∧ ‖s‖ = max ‖a‖ ‖ρ‖ ∧
      v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
  rcases le_or_gt ‖a‖ ‖ρ‖ with h | h
  · have hA : w668408 c 0 ρ := by
      refine ⟨Or.inr rfl, hρ.2.1, hρ.2.2.1, ?_⟩
      rw [norm_zero, max_eq_right (norm_nonneg _)]
      have := hρ.2.2.2
      rwa [max_eq_right h] at this
    refine ⟨ρ, hA, (max_eq_right h).symm, ?_⟩
    rw [w357663 hE hρ hA rfl (by rw [sub_zero]; exact h) (w573381 a ρ hρ) (w573381 0 ρ hA)]
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact (not_lt.mpr (norm_nonneg ρ)) h
    have w978027 : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left h.le
    have hca : ‖c‖ < ‖a‖ := by
      have := hρ.2.2.2
      rwa [w978027] at this
    have w350689 : ‖a‖ < 1 := lt_of_le_of_lt (by rw [← w978027]; exact w367731) h2
    have hAa : w668408 c a a := ⟨hρ.1, ha0, w350689, by rw [max_self]; exact hca⟩
    have w671926 : w668408 c 0 a :=
      ⟨Or.inr rfl, ha0, w350689, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hca⟩
    refine ⟨a, w671926, w978027.symm, ?_⟩
    rw [← w357663 hE hAa w671926 rfl (le_of_eq (by rw [sub_zero])) (w573381 a a hAa) (w573381 0 a w671926)]
    exact w423113 hE w573381 L m hρ hAa h.le (Or.inr le_rfl)

theorem w843920 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {β : PadicAlgCl p} (hβ : w231743 c β) (x : F) (w332909 : u β x < 1) (L : (PadicAlgCl p)[X]) (m : ℕ)
    (hm : β ≠ 0 ∨ m = 0) (δ : PadicAlgCl p) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ σ, w668408 c β σ → ‖σ‖ < μ →
      v β σ (x - aeval z L / z ^ m) ≤ v β σ (algebraMap _ F δ)) :
    ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := by
  have hz : z ≠ 0 := by
    intro h
    exact hE.free (by
      rw [h, ← map_zero (algebraMap (PadicAlgCl p) F)]
      exact isAlgebraic_algebraMap 0)
  obtain ⟨M, t0, w846707, hM⟩ := w589709 hz β L m hm
  rw [← w846707]
  by_cases h0 : t0 = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  have hP := (hu β hβ).1
  have w916319 : ∀ t : PadicAlgCl p, t ≠ 0 → u β (algebraMap _ F t) = 1 := fun t ht =>
    w480587 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hP.1 _)
      (hP.2 t)
  have uc1 : ∀ t : PadicAlgCl p, u β (algebraMap _ F t) ≤ 1 := by
    intro t
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact zero_le'
    · exact (w916319 t ht).le
  have hzb : u β (z - algebraMap _ F β) < 1 := by
    have w713276 : u β (z - algebraMap _ F β) ≠ 0 := by
      intro h1
      have := (hu β hβ).2.1
      rw [h1] at this
      simp [w875373] at this
    exact w577093 w713276 (hP.1 _) (by rw [(hu β hβ).2.1]; exact one_pos)
  have w922698 : u β z ≤ 1 := by
    have e : z = (z - algebraMap _ F β) + algebraMap _ F β := by ring
    rw [e]
    exact ((u β).map_add _ _).trans (max_le hzb.le (uc1 β))
  have w172296 : u β (z ^ m) = 1 := by
    rcases hm with hb | hm0
    · have hlt : u β (z - algebraMap _ F β) < u β (algebraMap _ F β) := by
        rw [w916319 β hb]
        exact hzb
      have := (u β).map_add_eq_of_lt_left hlt
      rw [add_sub_cancel] at this
      rw [map_pow, this, w916319 β hb, one_pow]
    · rw [hm0, pow_zero, map_one]
  have hq : u β (aeval z M / z ^ m) ≤ 1 := by
    rw [Valuation.map_div, w172296, div_one]
    exact w669803 w922698 uc1 M
  obtain ⟨g, hg⟩ : ∃ g, g = x - aeval z L / z ^ m := ⟨_, rfl⟩
  have hgt : u β (g + algebraMap _ F t0) < 1 := by
    have e : g + algebraMap _ F t0 = x - (z - algebraMap _ F β) * (aeval z M / z ^ m) := by
      rw [hM, hg]
      ring
    rw [e]
    refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt w332909 ?_)
    rw [map_mul]
    calc _ ≤ u β (z - algebraMap _ F β) * 1 := mul_le_mul' le_rfl hq
      _ < 1 := by rw [mul_one]; exact hzb
  have w046248 : u β g = 1 := by
    have h1 : u β (g + algebraMap _ F t0) < u β (algebraMap _ F t0) := by
      rw [w916319 t0 h0]
      exact hgt
    have := (u β).map_sub_eq_of_lt_right h1
    rw [add_sub_cancel_right, w916319 t0 h0] at this
    exact this
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at w046248
    exact zero_ne_one w046248
  obtain ⟨κ, hκ, r, hr, hvb, w108786⟩ := w739233 hE w573381 hu hβ g hg0
  have w088828 : w875373 (u β g) = 0 := by
    rw [w046248]
    exact w034169
  rw [w088828, zpow_zero, mul_one] at hvb w108786
  have hκ' : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have w411376 : t0 / κ + 1 = 0 := by
    by_contra w713276
    have e : algebraMap _ F (t0 / κ + 1) = (g + algebraMap _ F t0) / algebraMap _ F κ -
        (g / algebraMap _ F κ - 1) := by
      rw [map_add, map_div₀, map_one]
      field_simp
      ring
    have hlt : u β (algebraMap _ F (t0 / κ + 1)) < 1 := by
      rw [e]
      refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt ?_ w108786)
      rw [Valuation.map_div, w916319 κ hκ, div_one]
      exact hgt
    rw [w916319 _ w713276] at hlt
    exact lt_irrefl _ hlt
  have w256465 : ‖t0‖ = ‖κ‖ := by
    have e : t0 = -κ := by
      field_simp at w411376
      linear_combination w411376
    rw [e, norm_neg]
  obtain ⟨σ, w732630, hσ⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr (lt_min hμ one_pos))
  have w355918 : σ ≠ 0 := norm_pos_iff.mp w732630
  have hA : w668408 c β σ := by
    refine ⟨Or.inl hβ, w355918, lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    rcases hβ.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_max_of_lt_right w732630
    · exact lt_max_of_lt_left hc
  have h1 := hvb σ hA (lt_of_lt_of_le hσ (min_le_left _ _))
  have h2 := hL σ hA (lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_left _ _)))
  rw [← hg] at h2
  have hw := w573381 β σ hA
  have e1 : v β σ (g / algebraMap _ F κ) = 1 := by
    have := (v β σ).map_add_eq_of_lt_right (x := g / algebraMap _ F κ - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hκ')] at e1
  rw [w256465]
  exact (w815596 hw.1 hw.2.1 κ δ).2 (by rw [← e1]; exact h2)

theorem w602562 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : w286220 z c v r1 r2 x)
    {β : PadicAlgCl p} (hβ : w231743 c β) (w195375 : r1 ≤ ‖β‖) (w117257 : ‖β‖ ≤ r2) (w332909 : u β x < 1) :
    w286220 z c v r1 r2 (x / (z - algebraMap _ F β)) := by
  intro ε hε
  have hzt : ∀ t : PadicAlgCl p, z - algebraMap _ F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz : z ≠ 0 := by
    have := hzt 0
    rwa [map_zero, sub_zero] at this
  rcases le_or_gt r2 0 with w367731 | w367731
  · refine ⟨0, 0, fun _ => rfl, fun a ρ hA _ hmax => ?_⟩
    exfalso
    have := norm_pos_iff.mpr hA.2.1
    linarith [le_max_right ‖a‖ ‖ρ‖]
  have w116073 : ∀ m : ℕ, (r1 = 0 → m = 0) → β ≠ 0 ∨ m = 0 := by
    intro m hm
    by_cases hb : β = 0
    · right
      apply hm
      rw [hb, norm_zero] at w195375
      linarith
    · exact Or.inl hb
  obtain ⟨μ, hμ, w953384⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ σ : PadicAlgCl p, ‖σ‖ < μ →
      r1 ≤ max ‖β‖ ‖σ‖ ∧ max ‖β‖ ‖σ‖ ≤ r2 := by
    by_cases hb : β = 0
    · refine ⟨r2, w367731, fun σ hσ => ?_⟩
      rw [hb, norm_zero] at w195375 ⊢
      rw [max_eq_right (norm_nonneg _)]
      exact ⟨by linarith [norm_nonneg σ], hσ.le⟩
    · refine ⟨‖β‖, norm_pos_iff.mpr hb, fun σ hσ => ?_⟩
      rw [max_eq_left hσ.le]
      exact ⟨w195375, w117257⟩
  have hres : ∀ (L : (PadicAlgCl p)[X]) (m : ℕ) (δ : PadicAlgCl p), (r1 = 0 → m = 0) →
      (∀ a ρ, w668408 c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
        v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F δ)) →
      ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := fun L m δ hm hL =>
    w843920 hE w573381 hu hβ x w332909 L m (w116073 m hm) δ hμ
      (fun σ hA hσ => hL β σ hA (w953384 σ hσ).1 (w953384 σ hσ).2)
  obtain ⟨β', w512833, w803585, w645889⟩ : ∃ β' : PadicAlgCl p, β' ≠ 0 ∧ ‖β'‖ < 1 ∧
      ∀ (L : (PadicAlgCl p)[X]) (m : ℕ), (r1 = 0 → m = 0) → ∀ a ρ, w668408 c a ρ →
        r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → ∃ s, w668408 c 0 s ∧ r1 ≤ ‖s‖ ∧ ‖s‖ ≤ r2 ∧
          v 0 s (algebraMap _ F β') ≤ v 0 s (z - algebraMap _ F β) ∧
          v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
    by_cases hb : β = 0
    · have w535795 : r1 = 0 := by
        rw [hb, norm_zero] at w195375
        linarith
      obtain ⟨s0, hs0, w656443⟩ := NormedField.exists_norm_lt (PadicAlgCl p) w367731
      have w709825 : s0 ≠ 0 := norm_pos_iff.mp hs0
      have w671926 : w668408 c 0 s0 := by
        refine ⟨Or.inr rfl, w709825, by linarith, ?_⟩
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        rcases hc with hc | hc
        · rw [hc, norm_zero]
          exact hs0
        · exfalso
          rw [w535795] at hc
          exact (not_lt.mpr (norm_nonneg c)) hc
      refine ⟨s0, w709825, by linarith, fun L m hm a ρ hA w860464 h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := w257438 hE w573381 L m h2 hA h2'
      rcases le_or_gt ‖s0‖ ‖s‖ with hss | hss
      · refine ⟨s, hs, by rw [hsn]; exact w860464, by rw [hsn]; exact h2', ?_, hle⟩
        have hw := w573381 0 s hs
        exact ((w815596 hw.1 hw.2.1 s0 s).1 hss).trans
          (w490830 hw hs.2.1 β).1
      · refine ⟨s0, w671926, by rw [w535795]; exact norm_nonneg _, w656443.le,
          (w490830 (w573381 0 s0 w671926) w709825 β).1, ?_⟩
        exact hle.trans (w423113 hE w573381 L m hs w671926 hss.le (Or.inl (hm w535795)))
    · refine ⟨β, hb, hβ.1, fun L m hm a ρ hA w860464 h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := w257438 hE w573381 L m h2 hA h2'
      refine ⟨s, hs, by rw [hsn]; exact w860464, by rw [hsn]; exact h2', ?_, hle⟩
      have := (w490830 (w573381 0 s hs) hs.2.1 β).2
      rwa [zero_sub, map_neg, Valuation.map_neg] at this
  have w522544 : ε * β' ≠ 0 := mul_ne_zero hε w512833
  obtain ⟨L, m, hm, hL⟩ := hx (ε * β') w522544
  obtain ⟨M, t0, w846707, hM⟩ := w589709 hz β L m (w116073 m hm)
  refine ⟨M, m, hm, fun a ρ hA w860464 h2' => ?_⟩
  have hw := w573381 a ρ hA
  have w401770 := hA.2.1
  have w604623 : ε * β' * ρ ≠ 0 := mul_ne_zero w522544 w401770
  obtain ⟨L', m', hm', hL'⟩ := hx (ε * β' * ρ) w604623
  obtain ⟨M', w579078, w842969, hM'⟩ := w589709 hz β L' m' (w116073 m' hm')
  have ht : ‖t0‖ ≤ ‖ε * β'‖ := by
    rw [w846707]
    exact hres L m _ hm hL
  have ht' : ‖w579078‖ ≤ ‖ε * β' * ρ‖ := by
    rw [w842969]
    exact hres L' m' _ hm' hL'
  have w884580 : ‖ε * β' * ρ‖ ≤ ‖ε * β'‖ := by
    rw [norm_mul (ε * β') ρ]
    exact mul_le_of_le_one_right (norm_nonneg _) hA.2.2.1.le
  have w658985 : ‖ε * β' * ρ‖ ≤ ‖ε * ρ‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖ε‖ * ‖β'‖ * ‖ρ‖ = (‖ε‖ * ‖ρ‖) * ‖β'‖ := by ring
      _ ≤ (‖ε‖ * ‖ρ‖) * 1 := mul_le_mul_of_nonneg_left w803585.le (by positivity)
      _ = ‖ε‖ * ‖ρ‖ := mul_one _
  have w713276 := (Valuation.ne_zero_iff (v a ρ)).mpr (hzt β)
  have w881154 : v a ρ (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') ≤
      v a ρ (algebraMap _ F ε) := by
    have e : x / (z - algebraMap _ F β) - aeval z M' / z ^ m' =
        (x - aeval z L' / z ^ m' + algebraMap _ F w579078) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, div_mul_cancel₀ _ (hzt β), mul_comm _ (z - _), hM']
      ring
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr w713276)]
    have hnum : v a ρ (x - aeval z L' / z ^ m' + algebraMap _ F w579078) ≤
        v a ρ (algebraMap _ F (ε * β' * ρ)) :=
      ((v a ρ).map_add _ _).trans (max_le (hL' a ρ hA w860464 h2')
        ((w815596 hw.1 hw.2.1 _ _).1 ht'))
    refine hnum.trans ?_
    calc v a ρ (algebraMap _ F (ε * β' * ρ)) ≤ v a ρ (algebraMap _ F (ε * ρ)) :=
          (w815596 hw.1 hw.2.1 _ _).1 w658985
      _ = v a ρ (algebraMap _ F ε) * v a ρ (algebraMap _ F ρ) := by rw [map_mul, map_mul]
      _ ≤ v a ρ (algebraMap _ F ε) * v a ρ (z - algebraMap _ F β) :=
          mul_le_mul' le_rfl (w490830 hw w401770 β).1
  have w251543 : v a ρ (aeval z M' / z ^ m' - aeval z M / z ^ m) ≤ v a ρ (algebraMap _ F ε) := by
    have eq : aeval z M' / z ^ m' - aeval z M / z ^ m =
        aeval z (M' * X ^ m - M * X ^ m') / z ^ (m' + m) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, pow_add]
      field_simp
    have hmm : r1 = 0 → m' + m = 0 := fun h => by rw [hm' h, hm h]
    obtain ⟨s, hs, hs1, w344415, w168988, hle⟩ := w645889 _ _ hmm a ρ hA w860464 h2'
    rw [← eq] at hle
    refine hle.trans ?_
    have hws := w573381 0 s hs
    have w335074 : v 0 s (algebraMap _ F ε) = v a ρ (algebraMap _ F ε) :=
      w682394 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε))
        ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε)) (hws.1 _) (hw.1 _)
        (by rw [hws.2.1, hw.2.1])
    rw [← w335074]
    have hmax : max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := by
      rw [norm_zero, max_eq_right (norm_nonneg _)]
    have hA1 := hL 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact w344415)
    have hA2 := hL' 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact w344415)
    have e : aeval z M' / z ^ m' - aeval z M / z ^ m = ((aeval z L' / z ^ m' - x) +
        (x - aeval z L / z ^ m) + algebraMap _ F (t0 - w579078)) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, mul_comm (aeval z M' / z ^ m'),
        mul_comm (aeval z M / z ^ m), hM', hM, map_sub]
      ring
    have hns := (Valuation.ne_zero_iff (v 0 s)).mpr (hzt β)
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hns)]
    have hc0 := w815596 hws.1 hws.2.1
    have hnum : v 0 s ((aeval z L' / z ^ m' - x) + (x - aeval z L / z ^ m) +
        algebraMap _ F (t0 - w579078)) ≤ v 0 s (algebraMap _ F (ε * β')) := by
      refine ((v 0 s).map_add _ _).trans (max_le (((v 0 s).map_add _ _).trans (max_le ?_ hA1)) ?_)
      · rw [Valuation.map_sub_swap]
        exact hA2.trans ((hc0 _ _).1 w884580)
      · rw [map_sub]
        exact (v 0 s).map_sub_le ((hc0 _ _).1 ht) ((hc0 _ _).1 (ht'.trans w884580))
    refine hnum.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' le_rfl w168988
  have e : x / (z - algebraMap _ F β) - aeval z M / z ^ m =
      (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') +
        (aeval z M' / z ^ m' - aeval z M / z ^ m) := by ring
  rw [e]
  exact ((v a ρ).map_add _ _).trans (max_le w881154 w251543)

theorem w240095 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · refine le_of_eq (w480587 ?_ (hu.1 _) (hu.2 t))
    exact (Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)

theorem w505714 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : w240037 z η b u) : u (z - algebraMap _ F b) < 1 := by
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h1 := hu.2.1
    rw [h] at h1
    simp [w875373] at h1
  exact w577093 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)

theorem w195314 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : w240037 z η b u) (γ : PadicAlgCl p) : u (z - algebraMap _ F γ) ≤ 1 := by
  have he : z - algebraMap _ F γ = (z - algebraMap _ F b) + algebraMap _ F (b - γ) := by
    rw [map_sub]; ring
  rw [he]
  exact Valuation.map_add_le u (w505714 hu).le (w240095 hu.1 _)

theorem w617262 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (S : Multiset (PadicAlgCl p)) (hS : ∀ γ ∈ S, r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) :
    ∀ x : F, (∀ b, w231743 c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) →
      w286220 z c v r1 r2 (x * (S.map fun γ => z - algebraMap _ F γ).prod) →
      w286220 z c v r1 r2 x := by
  induction S using Multiset.induction_on with
  | empty => intro x _ h; simpa using h
  | cons β S ih =>
    intro x hx h
    have hβ := hS β (Multiset.mem_cons_self β S)
    have hb : w231743 c β := ⟨lt_of_le_of_lt hβ.2 h2, hc.imp id fun h => lt_of_lt_of_le h hβ.1⟩
    have w713276 : z - algebraMap _ F β ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hE.free (by rw [h0]; exact isAlgebraic_algebraMap β)
    have hy : w286220 z c v r1 r2 (x * (z - algebraMap _ F β)) := by
      refine ih (fun γ hγ => hS γ (Multiset.mem_cons_of_mem hγ)) _ ?_ ?_
      · intro b hb' hb1 hb2
        rw [map_mul]
        exact mul_le_one' (hx b hb' hb1 hb2) (w195314 (hu b hb') β)
      · simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_comm, mul_left_comm] using h
    rw [← mul_div_cancel_right₀ x w713276]
    refine w602562 hE w573381 hu h1 h12 h2 hc _ hy hb hβ.1 hβ.2 ?_
    rw [map_mul]
    calc u β x * u β (z - algebraMap _ F β) ≤ u β (z - algebraMap _ F β) := by
          rw [mul_comm]; exact mul_le_one' le_rfl (hx β hb hβ.1 hβ.2)
      _ < 1 := w505714 (hu β hb)


theorem w139370 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : ∀ b, w231743 c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) :
    w286220 z c v r1 r2 x := by
  obtain ⟨hC, -, -, hG, -, hMul⟩ := w243974 hE w573381 h1 h12 h2 hc
  obtain ⟨A, Q, hQ, w558320⟩ := w587106 hE x
  have hA := w066115 hE w573381 h1 h12 h2 hc A
  classical
  set f : PadicAlgCl p → F := fun γ => z - algebraMap _ F γ with hf
  set W := Q.roots.filter (fun γ => r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) with hW
  set O := Q.roots.filter (fun γ => ¬ (r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2)) with hO
  have hsplit : (Q.roots.map f).prod = (W.map f).prod * (O.map f).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hW, hO, Multiset.filter_add_not]
  have hQe : aeval z Q = algebraMap _ F Q.leadingCoeff * (Q.roots.map f).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp [f]
  have hQz : aeval z Q ≠ 0 := fun h => hE.free ⟨Q, hQ, h⟩
  rw [hQe, hsplit] at hQz
  have hl : algebraMap _ F Q.leadingCoeff ≠ 0 := left_ne_zero_of_mul hQz
  have w214008 : (W.map f).prod * (O.map f).prod ≠ 0 := right_ne_zero_of_mul hQz
  have w339715 : (W.map f).prod ≠ 0 := left_ne_zero_of_mul w214008
  have w313416 : (O.map f).prod ≠ 0 := right_ne_zero_of_mul w214008
  have hy : x * (W.map f).prod = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A *
      (algebraMap _ F Q.leadingCoeff)⁻¹ * (O.map fun γ => (f γ)⁻¹).prod := by
    rw [w558320, hQe, hsplit, Multiset.prod_map_inv]
    field_simp
  have w815067 : w286220 z c v r1 r2 (algebraMap _ F Q.leadingCoeff)⁻¹ := by
    simpa [map_inv₀] using hC Q.leadingCoeff⁻¹
  have w455965 : w286220 z c v r1 r2 (O.map fun γ => (f γ)⁻¹).prod := by
    refine Multiset.prod_induction _ _ (fun a b ha hb => hMul a b ha hb) ?_ ?_
    · simpa using hC 1
    · intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      have hγ' := (Multiset.mem_filter.1 hγ).2
      have hout : ‖γ‖ < r1 ∨ r2 < ‖γ‖ := by
        rcases le_or_gt r1 ‖γ‖ with hr | hr
        · exact Or.inr (lt_of_not_ge fun hh => hγ' ⟨hr, hh⟩)
        · exact Or.inl hr
      exact hG γ hout
  have hyw : w286220 z c v r1 r2 (x * (W.map f).prod) := by
    rw [hy]
    exact hMul _ _ (hMul _ _ hA w815067) w455965
  exact w617262 hE w573381 hu h1 h12 h2 hc W (fun γ hγ => (Multiset.mem_filter.1 hγ).2) x
    hx hyw

theorem w568696 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0)
    (w278936 : w875373 γ' = 0) : γ ≤ γ' ↔ w553964 γ ≤ w553964 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  have w246520 : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [w553964]
  have w331628 : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [w553964]
  have w224943 : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [w875373]
  have w529526 : w875373 (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [w875373]
  rw [w224943, neg_eq_zero] at w088828
  rw [w529526, neg_eq_zero] at w278936
  rw [w246520, w331628, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [w088828, w278936]⟩

theorem w109855 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) ≤ w (algebraMap _ F t') ↔ ‖t‖ ≤ ‖t'‖ := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases ht' : t' = 0
  · subst ht'
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le') (by simpa using ht)
    · intro h
      exact absurd (norm_le_zero_iff.mp h) ht
  rw [w568696 (by simpa using ht) (by simpa using ht') (hw.1 _) (hw.1 _),
    hw.2.1, hw.2.1, Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')]

theorem w786594 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) < w (algebraMap _ F t') ↔ ‖t‖ < ‖t'‖ := by
  rw [← not_le, ← not_le, w109855 hw]

theorem w407480 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = (P.comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (P.coeff n * s ^ n)) := by
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have hq : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (C s * X) = z := by
    simp only [map_zero, sub_zero, map_mul, aeval_C, aeval_X]
    field_simp
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (P.comp (C s * X)) =
      aeval z P := by
    rw [aeval_comp, hq]
  rw [← hz, hw.2.2.1]
  simp only [comp_C_mul_X_coeff]

theorem w677264 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) (t : PadicAlgCl p) :
    w (aeval z P) ≤ w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n ≤ ‖t‖ := by
  rw [w407480 hw hs, Finset.sup_le_iff]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (w109855 hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_nonneg _
  · intro h n _
    rw [w109855 hw, norm_mul, norm_pow]
    exact h n

theorem w540316 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) {t : PadicAlgCl p}
    (ht : t ≠ 0) :
    w (aeval z P) < w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n < ‖t‖ := by
  have hbot : (⊥ : Γ) < w (algebraMap _ F t) := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have h' : w (algebraMap _ F t) = 0 := h
    simp [ht] at h'
  rw [w407480 hw hs, Finset.sup_lt_iff hbot]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (w786594 hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_pos_iff.mpr ht
  · intro h n _
    rw [w786594 hw, norm_mul, norm_pow]
    exact h n

theorem w550741 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have h := w407480 hw hs X
  rw [aeval_X, X_comp, support_C_mul_X hs, Finset.sup_singleton, coeff_X_one, one_mul,
    pow_one] at h
  exact h

theorem w829414 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hy : y ≠ 0) : w (x / y) < 1 ↔ w x < w y := by
  have hwy : w y ≠ 0 := by simpa using hy
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hwy)]

theorem w476647 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ i0 w674330 : ℕ, (∀ a, ‖P.coeff a‖ ≤ A) ∧ ‖P.coeff i0‖ = A ∧
      ‖P.coeff w674330‖ = A ∧ ∀ a, ‖P.coeff a‖ = A → i0 ≤ a ∧ a ≤ w674330 := by
  obtain ⟨a0, ha0, hmax⟩ :=
    P.support.exists_max_image (fun a => ‖P.coeff a‖) (support_nonempty.mpr hP)
  have hA : 0 < ‖P.coeff a0‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp ha0)
  have hle : ∀ a, ‖P.coeff a‖ ≤ ‖P.coeff a0‖ := by
    intro a
    by_cases ha : a ∈ P.support
    · exact hmax a ha
    · rw [Polynomial.notMem_support_iff.mp ha, norm_zero]
      exact hA.le
  set S := P.support.filter (fun a => ‖P.coeff a‖ = ‖P.coeff a0‖) with w677583
  have hS : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, rfl⟩⟩
  refine ⟨‖P.coeff a0‖, hA, S.min' hS, S.max' hS, hle, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    (Finset.mem_filter.mp (S.max'_mem hS)).2, fun a ha => ?_⟩
  have haS : a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h0 => ?_, ha⟩
    rw [h0, norm_zero] at ha
    linarith
  exact ⟨S.min'_le a haS, S.le_max' a haS⟩

theorem w963344 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hAB : 0 < A * B) {i j : ℕ} (hPi : ‖P.coeff i‖ = A) (w871645 : ‖Q.coeff j‖ = B)
    (hlt : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j), x ≠ (i, j) →
      ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ < A * B) :
    ‖(P * Q).coeff (i + j)‖ = A * B := by
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have w623877 : ‖P.coeff i * Q.coeff j‖ = A * B := by rw [norm_mul, hPi, w871645]
  have w220781 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      P.coeff x.1 * Q.coeff x.2‖ < A * B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty
      with h | h
    · rw [h, Finset.sum_empty, norm_zero]
      exact hAB
    · obtain ⟨x, hx, hx'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
        (fun x => P.coeff x.1 * Q.coeff x.2)
      obtain ⟨w713276, hxm⟩ := Finset.mem_erase.mp hx
      refine hx'.trans_lt ?_
      rw [norm_mul]
      exact hlt x hxm w713276
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [w623877]; exact w220781.ne'),
    w623877, max_eq_left w220781.le]

theorem w983827 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hA : 0 ≤ A) (hP : ∀ a, ‖P.coeff a‖ ≤ A) (hQ : ∀ b, ‖Q.coeff b‖ ≤ B) (N : ℕ) :
    ‖(P * Q).coeff N‖ ≤ A * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQ 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hA

theorem w506963 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (e : ℕ) (he : ∀ N, N ≠ e → ‖(P * Q).coeff N‖ < ‖(P * Q).coeff e‖) :
    ∃ d, ∀ k, k ≠ d → ‖P.coeff k‖ < ‖P.coeff d‖ := by
  obtain ⟨A, hA, i0, w674330, w704251, w802658, hi1, w068318⟩ := w476647 P hP
  obtain ⟨B, hB, w271445, w630743, w227398, hj0, hj1, w805397⟩ := w476647 Q hQ
  have hAB := mul_pos hA hB
  have hbound := w983827 P Q hA.le w704251 w227398
  have w341802 : ∀ a, (a < i0 ∨ w674330 < a) → ‖P.coeff a‖ < A := fun a ha =>
    lt_of_le_of_ne (w704251 a) fun h' => by have := w068318 a h'; omega
  have w997735 : ∀ b, (b < w271445 ∨ w630743 < b) → ‖Q.coeff b‖ < B := fun b hb =>
    lt_of_le_of_ne (w227398 b) fun h' => by have := w805397 b h'; omega
  have w703051 : ∀ a b, ‖P.coeff a‖ < A → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ ‖P.coeff a‖ * B :=
          mul_le_mul_of_nonneg_left (w227398 b) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_right h hB
  have w395106 : ∀ a b, ‖Q.coeff b‖ < B → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ A * ‖Q.coeff b‖ :=
          mul_le_mul_of_nonneg_right (w704251 a) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_left h hA
  have w800715 : ‖(P * Q).coeff (i0 + w271445)‖ = A * B := by
    refine w963344 P Q hAB w802658 hj0 fun x hx w713276 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i0 with h | h | h
    · exact w703051 _ _ (w341802 _ (Or.inl h))
    · exact absurd (Prod.ext h (by dsimp only; omega)) w713276
    · exact w395106 _ _ (w997735 _ (Or.inl (by omega)))
  have w539582 : ‖(P * Q).coeff (w674330 + w630743)‖ = A * B := by
    refine w963344 P Q hAB hi1 hj1 fun x hx w713276 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 w674330 with h | h | h
    · exact w395106 _ _ (w997735 _ (Or.inr (by omega)))
    · exact absurd (Prod.ext h (by dsimp only; omega)) w713276
    · exact w703051 _ _ (w341802 _ (Or.inr h))
  have e1 : i0 + w271445 = e := by
    by_contra w713276
    have := he _ w713276
    rw [w800715] at this
    linarith [hbound e]
  have e2 : w674330 + w630743 = e := by
    by_contra w713276
    have := he _ w713276
    rw [w539582] at this
    linarith [hbound e]
  have hii : i0 ≤ w674330 := (w068318 _ w802658).2
  have w610183 : w271445 ≤ w630743 := (w805397 _ hj0).2
  refine ⟨i0, fun k hk => ?_⟩
  rw [w802658]
  refine lt_of_le_of_ne (w704251 k) fun h' => hk ?_
  have := w068318 k h'
  omega

theorem w323104 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hz : z ≠ 0) {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) (L M : (PadicAlgCl p)[X]) (m n : ℕ)
    (h : w (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d := by
  have w629826 : z ^ (m + n) ≠ 0 := pow_ne_zero _ hz
  have heq : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
      aeval z (L * M - X ^ (m + n)) / z ^ (m + n) := by
    simp only [map_sub, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [heq, w829414 w w629826, map_pow, w550741 hw hs,
    show w (algebraMap _ F s) ^ (m + n) = w (algebraMap _ F (s ^ (m + n))) by
      rw [map_pow, map_pow],
    w540316 hw hs _ (pow_ne_zero _ hs)] at h
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hE : ∀ N, ‖(L * M).coeff N - if N = m + n then 1 else 0‖ * ‖s‖ ^ N < ‖s‖ ^ (m + n) := by
    intro N
    have := h N
    rwa [coeff_sub, coeff_X_pow, norm_pow] at this
  have hdiag : ‖(L * M).coeff (m + n)‖ = 1 := by
    have h1 := hE (m + n)
    rw [if_pos rfl] at h1
    have h2 : ‖(L * M).coeff (m + n) - 1‖ < 1 := by
      have hp : 0 < ‖s‖ ^ (m + n) := pow_pos hs0 _
      nlinarith
    have h3 : (L * M).coeff (m + n) = 1 + ((L * M).coeff (m + n) - 1) := by ring
    rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne'),
      norm_one, max_eq_left h2.le]
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hsn : s ∈ nonZeroDivisors (PadicAlgCl p) := mem_nonZeroDivisors_of_ne_zero hs
  have hPQ : L.comp (C s * X) * M.comp (C s * X) = (L * M).comp (C s * X) :=
    (Polynomial.mul_comp L M _).symm
  obtain ⟨d, hd⟩ := w506963 (L.comp (C s * X)) (M.comp (C s * X))
    (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn]) (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn])
    (m + n) (by
      intro N hN
      rw [hPQ, comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow,
        hdiag, one_mul]
      have := hE N
      rwa [if_neg hN, sub_zero] at this)
  refine ⟨d, fun k hk => ?_⟩
  have := hd k hk
  rwa [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow] at this

theorem w397570 {p : ℕ} [Fact p.Prime] (L : (PadicAlgCl p)[X])
    {s s' : PadicAlgCl p} (hs0 : 0 < ‖s‖) (hss : ‖s‖ < ‖s'‖) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff i‖ * ‖s‖ ^ i)
    (hj : ∀ k, k ≠ j → ‖L.coeff k‖ * ‖s'‖ ^ k < ‖L.coeff j‖ * ‖s'‖ ^ j) :
    ∃ τ : PadicAlgCl p, ‖s‖ < ‖τ‖ ∧ ‖τ‖ < ‖s'‖ ∧ ∃ k, k ≠ i ∧
      ‖L.coeff k‖ * ‖τ‖ ^ k = ‖L.coeff i‖ * ‖τ‖ ^ i ∧
      ∀ k', ‖L.coeff k'‖ * ‖τ‖ ^ k' ≤ ‖L.coeff i‖ * ‖τ‖ ^ i := by
  have w782775 : 0 < ‖s'‖ := hs0.trans hss
  have w467514 : 0 < ‖L.coeff i‖ := by
    have h1 := hi j hij.symm
    have h2 : 0 ≤ ‖L.coeff j‖ * ‖s‖ ^ j := by positivity
    rcases (norm_nonneg (L.coeff i)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have w162880 : 0 < ‖L.coeff j‖ := by
    have h1 := hj i hij
    have h2 : 0 ≤ ‖L.coeff i‖ * ‖s'‖ ^ i := by positivity
    rcases (norm_nonneg (L.coeff j)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hij' : i < j := by
    by_contra hle
    push_neg at hle
    obtain ⟨d, hd⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    have h1 := hi j hij.symm
    have h2 := hj i hij
    rw [hd, pow_add] at h1 h2
    have hpos : 0 < ‖s‖ ^ j := pow_pos hs0 j
    have w860464 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s‖ ^ d := by
      rw [hd]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ j) ?_ hpos.le
      linarith
    have h3 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s'‖ ^ d :=
      w860464.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss.le d)
        (norm_nonneg _))
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos w782775 j)
    rw [hd] at h4
    linarith
  have w432456 : ∀ k, ∃ τ : PadicAlgCl p, i < k → τ ^ (k - i) = L.coeff i / L.coeff k := by
    intro k
    by_cases hk : i < k
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (L.coeff i / L.coeff k)
        (by omega : 0 < k - i)
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w633036 w475834 using w432456
  set S := L.support.filter (fun k => i < k) with w677583
  have w839087 : j ∈ S :=
    Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp w162880), hij'⟩
  obtain ⟨w450000, w209474, w125033⟩ := S.exists_min_image (fun k => ‖w633036 k‖) ⟨j, w839087⟩
  have hnorm : ∀ k ∈ S, ‖L.coeff k‖ * ‖w633036 k‖ ^ (k - i) = ‖L.coeff i‖ := by
    intro k hk
    obtain ⟨w099518, hik⟩ := Finset.mem_filter.mp hk
    have w862522 : ‖L.coeff k‖ ≠ 0 := norm_ne_zero_iff.mpr (Polynomial.mem_support_iff.mp w099518)
    rw [← norm_pow, w475834 k hik, norm_div]
    field_simp
  have hsplit : ∀ (r : ℝ) (a b : ℕ), a ≤ b → r ^ b = r ^ (b - a) * r ^ a := by
    intro r a b hab
    rw [← pow_add, Nat.sub_add_cancel hab]
  obtain ⟨w937725, w685305⟩ := Finset.mem_filter.mp w209474
  have w479874 : ‖s‖ < ‖w633036 w450000‖ := by
    have h1 := hi w450000 (by omega)
    rw [hsplit _ i w450000 w685305.le] at h1
    have w418980 : 0 < ‖L.coeff w450000‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp w937725)
    have h2 : ‖L.coeff w450000‖ * ‖s‖ ^ (w450000 - i) < ‖L.coeff w450000‖ * ‖w633036 w450000‖ ^ (w450000 - i) := by
      rw [hnorm w450000 w209474]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ i) ?_ (pow_pos hs0 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (w450000 - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 w418980.le)
  have w803262 : ‖w633036 w450000‖ < ‖s'‖ := by
    refine (w125033 j w839087).trans_lt ?_
    have h1 := hj i hij
    rw [hsplit _ i j hij'.le] at h1
    have h2 : ‖L.coeff j‖ * ‖w633036 j‖ ^ (j - i) < ‖L.coeff j‖ * ‖s'‖ ^ (j - i) := by
      rw [hnorm j w839087]
      refine lt_of_mul_lt_mul_right (a := ‖s'‖ ^ i) ?_ (pow_pos w782775 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (j - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 w162880.le)
  refine ⟨w633036 w450000, w479874, w803262, w450000, by omega, ?_, fun k' => ?_⟩
  · rw [hsplit _ i w450000 w685305.le, ← mul_assoc, hnorm w450000 w209474]
  · rcases lt_trichotomy k' i with h | h | h
    · have h1 := hi k' (by omega)
      rw [hsplit _ k' i h.le] at h1
      have h2 : ‖L.coeff k'‖ < ‖L.coeff i‖ * ‖s‖ ^ (i - k') := by
        refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ k') ?_ (pow_pos hs0 k').le
        linarith
      have h3 : ‖L.coeff k'‖ ≤ ‖L.coeff i‖ * ‖w633036 w450000‖ ^ (i - k') :=
        h2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le w479874.le _)
          (norm_nonneg _))
      rw [hsplit _ k' i h.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg (w633036 w450000)) k')
      linarith
    · rw [h]
    · by_cases hk' : k' ∈ L.support
      · have w547084 : k' ∈ S := Finset.mem_filter.mpr ⟨hk', h⟩
        have h1 : ‖w633036 w450000‖ ^ (k' - i) ≤ ‖w633036 k'‖ ^ (k' - i) :=
          pow_le_pow_left₀ (norm_nonneg _) (w125033 k' w547084) _
        have h2 : ‖L.coeff k'‖ * ‖w633036 w450000‖ ^ (k' - i) ≤ ‖L.coeff i‖ := by
          rw [← hnorm k' w547084]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        rw [hsplit _ i k' h.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
      · rw [Polynomial.notMem_support_iff.mp hk', norm_zero, zero_mul]
        positivity

theorem w525068 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (L M : (PadicAlgCl p)[X]) (m n : ℕ) {r1 r2 : ℝ}
    (w944725 : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hE.free isAlgebraic_zero
  have hdom : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d :=
    fun s hs h1 h2 => w323104 hz (w573381 0 s hs) hs.2.1 L M m n (w944725 s hs h1 h2)
  by_cases hW : ∃ s0, w668408 c 0 s0 ∧ r1 ≤ ‖s0‖ ∧ ‖s0‖ ≤ r2
  swap
  · exact ⟨1, one_ne_zero, 0, fun s hs h1 h2 => absurd ⟨s, hs, h1, h2⟩ hW⟩
  obtain ⟨s0, hs0, w254759, w574193⟩ := hW
  obtain ⟨d0, w579870⟩ := hdom s0 hs0 w254759 w574193
  have hmax : ∀ x : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖x‖ = ‖x‖ := fun x => by
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  have key : ∀ (w537118 w582664 : PadicAlgCl p) (i j : ℕ), w668408 c 0 w537118 → r1 ≤ ‖w537118‖ → w668408 c 0 w582664 →
      ‖w582664‖ ≤ r2 → ‖w537118‖ < ‖w582664‖ → i ≠ j →
      (∀ k, k ≠ i → ‖L.coeff k‖ * ‖w537118‖ ^ k < ‖L.coeff i‖ * ‖w537118‖ ^ i) →
      (∀ k, k ≠ j → ‖L.coeff k‖ * ‖w582664‖ ^ k < ‖L.coeff j‖ * ‖w582664‖ ^ j) → False := by
    intro w537118 w582664 i j ha w350689 hb hb2 hab hij hi hj
    have w388943 : 0 < ‖w537118‖ := norm_pos_iff.mpr ha.2.1
    obtain ⟨τ, hτ1, hτ2, k, hki, w145475, hkle⟩ := w397570 L w388943 hab hij hi hj
    have hτ : w668408 c 0 τ := by
      refine ⟨Or.inr rfl, norm_pos_iff.mp (w388943.trans hτ1), hτ2.trans hb.2.2.1, ?_⟩
      have := ha.2.2.2
      rw [hmax] at this ⊢
      exact this.trans hτ1
    obtain ⟨d', hd'⟩ := hdom τ hτ (w350689.trans hτ1.le) (hτ2.trans_le hb2).le
    by_cases hdi : d' = i
    · subst hdi
      exact absurd w145475 (hd' k hki).ne
    · exact absurd (hkle d') (not_le.mpr (hd' i (Ne.symm hdi)))
  have w789555 : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∀ k, k ≠ d0 → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d0‖ * ‖s‖ ^ d0 := by
    intro s hs h1 h2
    obtain ⟨d, hd⟩ := hdom s hs h1 h2
    by_cases w223204 : d = d0
    · subst w223204
      exact hd
    exfalso
    rcases lt_trichotomy ‖s0‖ ‖s‖ with h | h | h
    · exact key s0 s d0 d hs0 w254759 hs h2 h (Ne.symm w223204) w579870 hd
    · have ha := hd d0 (Ne.symm w223204)
      have hb := w579870 d w223204
      rw [h] at hb
      exact lt_asymm ha hb
    · exact key s s0 d d0 hs h1 hs0 w574193 h w223204 hd w579870
  have w262360 : L.coeff d0 ≠ 0 := by
    intro h0
    have := w579870 (d0 + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at this
    exact absurd this (not_lt.mpr (by positivity))
  refine ⟨L.coeff d0, w262360, (d0 : ℤ) - m, fun s hs h1 h2 => ?_⟩
  have hsn : s ≠ 0 := hs.2.1
  have hw := w573381 0 s hs
  have hκ : algebraMap _ F (L.coeff d0) ≠ 0 := by simpa using w262360
  have hden : algebraMap _ F (L.coeff d0) * z ^ d0 ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hz)
  have heq : aeval z L / z ^ m / (algebraMap _ F (L.coeff d0) * z ^ ((d0 : ℤ) - m)) - 1 =
      aeval z (L - C (L.coeff d0) * X ^ d0) / (algebraMap _ F (L.coeff d0) * z ^ d0) := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
    field_simp
  rw [heq, w829414 _ hden, map_mul, map_pow, w550741 hw hsn,
    show v 0 s (algebraMap _ F (L.coeff d0)) * v 0 s (algebraMap _ F s) ^ d0 =
      v 0 s (algebraMap _ F (L.coeff d0 * s ^ d0)) by rw [map_mul, map_pow, map_mul, map_pow],
    w540316 hw hsn _ (mul_ne_zero w262360 (pow_ne_zero _ hsn))]
  intro N
  rw [coeff_sub, coeff_C_mul_X_pow, norm_mul, norm_pow]
  by_cases hN : N = d0
  · subst hN
    rw [if_pos rfl, sub_self, norm_zero, zero_mul]
    exact mul_pos (norm_pos_iff.mpr w262360) (pow_pos (norm_pos_iff.mpr hsn) _)
  · rw [if_neg hN, sub_zero]
    exact w789555 s hs h1 h2 N hN

theorem w124492 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : w553964 γ < w553964 δ) :
    γ < δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hx : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have hy : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [w553964]
  rw [hx, hy] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem w828164 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η a ρ w) {t : PadicAlgCl p} (ht : t ≠ 0) :
    w (algebraMap _ F t) ≠ 0 ∧ w553964 (w (algebraMap _ F t)) = Real.log ‖t‖ :=
  ⟨(Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero (algebraMap _ F)).mpr ht), hw.2.1 t⟩

theorem w473319 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) {r1 r2 : ℝ} (g : F)
    (w054873 : w286220 z c v r1 r2 g) {a ρ σ : PadicAlgCl p} (hρ : w668408 c a ρ)
    (hσ : w668408 c a σ) (w322423 : ‖σ‖ ≤ ‖ρ‖) (hm : r1 = 0 ∨ ‖ρ‖ ≤ ‖a‖)
    (w653026 : r1 ≤ max ‖a‖ ‖ρ‖) (w337119 : max ‖a‖ ‖ρ‖ ≤ r2) (hσ1 : r1 ≤ max ‖a‖ ‖σ‖)
    (hσ2 : max ‖a‖ ‖σ‖ ≤ r2) : v a σ g ≤ v a ρ g := by
  by_contra hlt
  push Not at hlt
  have hg0 : v a σ g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  obtain ⟨ε, hε0, w007199⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (w553964 (v a σ g)))
  have hε : ε ≠ 0 := norm_pos_iff.mp hε0
  have w463900 : Real.log ‖ε‖ < w553964 (v a σ g) := (Real.log_lt_iff_lt_exp hε0).mpr w007199
  have w901946 : v a σ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := w828164 (w573381 a σ hσ) hε
    exact w124492 h1 hg0 (by rw [h2]; exact w463900)
  have w585043 : v a ρ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := w828164 (w573381 a ρ hρ) hε
    exact w124492 h1 hg0 (by rw [h2]; exact w463900)
  obtain ⟨L, m, hm0, hL⟩ := w054873 ε hε
  have w763151 : m = 0 ∨ ‖ρ‖ ≤ ‖a‖ := hm.imp hm0 id
  have hG := w423113 hE w573381 L m hσ hρ w322423 w763151
  have h1 := hL a σ hσ hσ1 hσ2
  have h2 := hL a ρ hρ w653026 w337119
  have w332497 : v a ρ (aeval z L / z ^ m) ≤
      max (v a ρ g) (v a ρ (g - aeval z L / z ^ m)) := by
    have := Valuation.map_sub (v a ρ) g (g - aeval z L / z ^ m)
    simpa using this
  have w496416 : v a σ g ≤
      max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) := by
    have := Valuation.map_add (v a σ) (g - aeval z L / z ^ m) (aeval z L / z ^ m)
    simpa using this
  have hlast : max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) < v a σ g :=
    max_lt (lt_of_le_of_lt h1 w901946)
      (lt_of_le_of_lt (hG.trans w332497) (max_lt hlt (lt_of_le_of_lt h2 w585043)))
  exact lt_irrefl _ (lt_of_le_of_lt w496416 hlast)

theorem w201308 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F)
    (hg : ∀ b, w231743 c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : w668408 c a ρ) (hσ : w668408 c a σ)
    (w322423 : ‖σ‖ ≤ ‖ρ‖) (w660186 : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  by_cases hc0 : c = 0
  · have w350689 : ‖a‖ < 1 := by
      rcases hρ.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact one_pos
    have h0 : (0 : ℝ) ≤ max ‖a‖ ‖ρ‖ := le_max_of_le_left (norm_nonneg a)
    have w054873 := w139370 hE w573381 hu le_rfl h0 (max_lt w350689 hρ.2.2.1) (Or.inl hc0) g
      (fun b hb _ _ => hg b hb)
    exact w473319 hE w573381 g w054873 hρ hσ w322423 (Or.inl rfl) h0 le_rfl
      (le_max_of_le_left (norm_nonneg a)) (max_le_max le_rfl w322423)
  · obtain ⟨w634888, w538380⟩ := w660186.resolve_left hc0
    have ha : w231743 c a := hρ.1.resolve_right (fun h => by
      rw [h, norm_zero] at w634888
      exact absurd w634888 (not_lt.mpr (norm_nonneg _)))
    have e1 : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left w538380
    have e2 : max ‖a‖ ‖σ‖ = ‖a‖ := max_eq_left w634888.le
    have w054873 := w139370 hE w573381 hu (norm_nonneg a) le_rfl ha.1
      (Or.inr (ha.2.resolve_left hc0)) g (fun b hb _ _ => hg b hb)
    exact w473319 hE w573381 g w054873 hρ hσ w322423 (Or.inr w538380) e1.ge e1.le e2.ge e2.le

theorem w087312 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w553964 γ ≤ w553964 δ)
    (h2 : w875373 γ = 0) (h3 : w875373 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have w246520 : w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [w553964]
  have w331628 : w553964 (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [w553964]
  have w224943 : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [w875373]
  have w529526 : w875373 (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [w875373]
  rw [w246520, w331628] at h1
  rw [w224943, neg_eq_zero] at h2
  rw [w529526, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem w631270 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, w875373 (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, w875373 (w' g) = 0)
    (w785386 : ∀ t : PadicAlgCl p, w553964 (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply w087312 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, w785386]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem w440848 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, w875373 (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : ‖t‖ < 1) : w (algebraMap _ F t) < 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_lt_one
  rw [w078509 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hw _), hwl]
  exact Real.log_neg (norm_pos_iff.mpr ht) h

theorem w803830 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, w875373 (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : 1 ≤ ‖t‖) : 1 ≤ w (algebraMap _ F t) := by
  have e := w631270 hw hwl hw hwl (t := 1) (t' := t) (by rw [norm_one]; exact h)
  rwa [map_one, Valuation.map_one] at e

theorem w254905 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have e := hw.2.2.1 X
  rw [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one, map_div₀] at e
  have hs' : w (algebraMap _ F s) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)
  exact (div_eq_one_iff_eq hs').mp e

theorem w499051 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : w360382 z η 0 s w) (P : (PadicAlgCl p)[X]) (n : ℕ) (hn : P.coeff n ≠ 0) :
    w (algebraMap _ F (P.coeff n)) ≤ w (aeval (z / algebraMap _ F s) P) := by
  have e := hw.2.2.1 P
  rw [map_zero, sub_zero] at e
  rw [e]
  exact Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) (mem_support_iff.mpr hn)

theorem w365411 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (L : (PadicAlgCl p)[X]) (m : ℕ) {r1 : ℝ}
    (hr : 0 < r1) :
    ∃ β : PadicAlgCl p, 1 ≤ ‖β‖ ∧ ∀ (s : PadicAlgCl p) (w : Valuation F Γ),
      w360382 z η 0 s w → s ≠ 0 → ‖s‖ < 1 → r1 ≤ ‖s‖ →
        w (aeval z L / z ^ m) ≤ w (algebraMap _ F β) := by
  obtain ⟨w564077, w814361⟩ := NormedField.exists_lt_norm (PadicAlgCl p)
    (1 + ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖)
  obtain ⟨w704652, w195375⟩ := NormedField.exists_lt_norm (PadicAlgCl p) (1 + r1⁻¹)
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr' : 0 ≤ r1⁻¹ := inv_nonneg.mpr hr.le
  refine ⟨w564077 * w704652 ^ m, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  intro s w hw hs hs1 hrs
  have hz := w254905 hw hs
  have hP : w (aeval z L) ≤ w (algebraMap _ F w564077) := by
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow, hz]
    have h1 : w (algebraMap _ F s) ^ i ≤ 1 := pow_le_one' (w440848 hw.1 hw.2.1 hs1).le i
    apply mul_le_one' _ h1
    apply w631270 hw.1 hw.2.1 hw.1 hw.2.1
    have : ‖L.coeff i‖ ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
      Finset.single_le_sum (f := fun i => ‖L.coeff i‖) (fun i _ => norm_nonneg _) hi
    linarith
  have w512847 : w z⁻¹ ≤ w (algebraMap _ F w704652) := by
    rw [map_inv₀, hz, ← map_inv₀, ← map_inv₀]
    apply w631270 hw.1 hw.2.1 hw.1 hw.2.1
    rw [norm_inv]
    have : ‖s‖⁻¹ ≤ r1⁻¹ := inv_anti₀ hr hrs
    linarith
  have e : w (algebraMap _ F (w564077 * w704652 ^ m)) =
      w (algebraMap _ F w564077) * w (algebraMap _ F w704652) ^ m := by
    rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  rw [e, div_eq_mul_inv, ← inv_pow, Valuation.map_mul, Valuation.map_pow]
  exact mul_le_mul' hP (pow_le_pow_left' w512847 m)

theorem w525438 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (ha : w (a - 1) < 1) (hb : w (b - 1) < 1) : w (a * b - 1) < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ha) hb
  rw [map_mul]
  exact Left.mul_lt_one_of_lt_of_le ha hb.le

theorem w020828 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F)
    (hg : g ≠ 0) {r1 r2 : ℝ} (h1 : 0 < r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (h0 : ∀ b, w231743 c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → w875373 (u b g) = 0) :
    (∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
    ∀ (κ : PadicAlgCl p) (k : ℤ) (s0 : PadicAlgCl p), w668408 c 0 s0 → r1 ≤ ‖s0‖ → ‖s0‖ ≤ r2 →
      v 0 s0 (g / (algebraMap _ F κ * z ^ k) - 1) < 1 →
      ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 → v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hmax : ∀ s : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := fun s => by
    rw [norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hu1 : ∀ b, w231743 c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b g = 1 := fun b hb hb1 hb2 =>
    w480587 ((Valuation.ne_zero_iff _).mpr hg) ((hu b hb).1.1 g) (h0 b hb hb1 hb2)
  have w948687 := w139370 hE w573381 hu h1.le h12 h2 hc g (fun b hb hb1 hb2 => (hu1 b hb hb1 hb2).le)
  have w603770 := w139370 hE w573381 hu h1.le h12 h2 hc g⁻¹ (fun b hb hb1 hb2 => by
    rw [map_inv₀, hu1 b hb hb1 hb2, inv_one])
  obtain ⟨L1, m1, -, w831488⟩ := w948687 1 one_ne_zero
  obtain ⟨w064955, n1, -, hM1⟩ := w603770 1 one_ne_zero
  obtain ⟨w704652, w195375, hB1⟩ := w365411 (z := z) (η := η) L1 m1 h1
  obtain ⟨w113818, w117257, w347809⟩ := w365411 (z := z) (η := η) w064955 n1 h1
  have hβ : 1 ≤ ‖w704652 * w113818‖ := by
    rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le w195375 w117257
  have w828037 : ‖w704652‖ ≤ ‖w704652 * w113818‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) w117257
  have w314044 : ‖w113818‖ ≤ ‖w704652 * w113818‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) w195375
  have hgB : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s g ≤ v 0 s (algebraMap _ F (w704652 * w113818)) ∧
        v 0 s g⁻¹ ≤ v 0 s (algebraMap _ F (w704652 * w113818)) := by
    intro s hs hs1 w344415
    have hw := w573381 0 s hs
    have w497691 : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have w088121 : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact w344415
    have w932243 : v 0 s (algebraMap _ F (1 : PadicAlgCl p)) ≤ v 0 s (algebraMap _ F (w704652 * w113818)) :=
      w631270 hw.1 hw.2.1 hw.1 hw.2.1 (by rw [norm_one]; exact hβ)
    constructor
    · have e : g = (g - aeval z L1 / z ^ m1) + aeval z L1 / z ^ m1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((w831488 0 s hs w497691 w088121).trans w932243)
      exact (hB1 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (w631270 hw.1 hw.2.1 hw.1 hw.2.1 w828037)
    · have e : g⁻¹ = (g⁻¹ - aeval z w064955 / z ^ n1) + aeval z w064955 / z ^ n1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hM1 0 s hs w497691 w088121).trans w932243)
      exact (w347809 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (w631270 hw.1 hw.2.1 hw.1 hw.2.1 w314044)
  obtain ⟨w873201, w401770, w653026⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have w814361 : w704652 * w113818 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    linarith
  have hε0 : w873201 / (w704652 * w113818) ≠ 0 := div_ne_zero (norm_pos_iff.mp w401770) w814361
  have w343387 : ‖w873201 / (w704652 * w113818) * (w704652 * w113818)‖ < 1 := by
    rw [div_mul_cancel₀ _ w814361]
    exact w653026
  have w638862 : ‖w873201 / (w704652 * w113818)‖ ≤ ‖w704652 * w113818‖ := by
    rw [norm_div]
    calc ‖w873201‖ / ‖w704652 * w113818‖ ≤ ‖w873201‖ := div_le_self (norm_nonneg _) hβ
      _ ≤ ‖w704652 * w113818‖ := by linarith
  obtain ⟨L, m, -, hL⟩ := w948687 _ hε0
  obtain ⟨M, n, -, hM⟩ := w603770 _ hε0
  have key : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s ((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) < 1 ∧
        v 0 s (g * (aeval z M / z ^ n - g⁻¹)) < 1 := by
    intro s hs hs1 w344415
    have hw := w573381 0 s hs
    have hB := hgB s hs hs1 w344415
    have w497691 : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have w088121 : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact w344415
    have eL := hL 0 s hs w497691 w088121
    have w717726 := hM 0 s hs w497691 w088121
    have w939711 : v 0 s (algebraMap _ F (w873201 / (w704652 * w113818))) * v 0 s (algebraMap _ F (w704652 * w113818)) < 1 := by
      rw [← Valuation.map_mul, ← map_mul]
      exact w440848 hw.1 hw.2.1 w343387
    have w245137 : v 0 s (aeval z M / z ^ n) ≤ v 0 s (algebraMap _ F (w704652 * w113818)) := by
      have e : aeval z M / z ^ n = g⁻¹ - (g⁻¹ - aeval z M / z ^ n) := by ring
      rw [e]
      exact Valuation.map_sub_le _ hB.2 (w717726.trans (w631270 hw.1 hw.2.1 hw.1 hw.2.1 w638862))
    constructor
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul' eL w245137) w939711
    · rw [Valuation.map_mul, mul_comm, Valuation.map_sub_swap]
      exact lt_of_le_of_lt (mul_le_mul' w717726 hB.1) w939711
  have w944725 : ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1 := by
    intro s hs hs1 w344415
    have e : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
        -((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) + g * (aeval z M / z ^ n - g⁻¹) := by
      rw [mul_sub g, mul_inv_cancel₀ hg]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (key s hs hs1 w344415).2
    rw [Valuation.map_neg]
    exact (key s hs hs1 w344415).1
  have w047994 : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, w668408 c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    obtain ⟨κ, hκ, k, hk⟩ := w525068 hE w573381 L M m n w944725
    refine ⟨κ, hκ, k, ?_⟩
    intro s hs hs1 w344415
    have w206190 := Valuation.map_eq_of_sub_lt (v 0 s)
      (x := 1) (y := aeval z L / z ^ m * (aeval z M / z ^ n))
      (by rw [Valuation.map_one]; exact w944725 s hs hs1 w344415)
    rw [Valuation.map_one] at w206190
    have w788170 : aeval z L / z ^ m ≠ 0 := by
      intro h
      rw [h, zero_mul, Valuation.map_zero] at w206190
      exact zero_ne_one w206190
    have w245137 : aeval z M / z ^ n ≠ 0 := by
      intro h
      rw [h, mul_zero, Valuation.map_zero] at w206190
      exact zero_ne_one w206190
    have hA : v 0 s (g / (aeval z L / z ^ m) - 1) < 1 := by
      have e : g / (aeval z L / z ^ m) - 1 = (g - aeval z L / z ^ m) * (aeval z M / z ^ n) /
          (aeval z L / z ^ m * (aeval z M / z ^ n)) := by
        rw [mul_div_mul_right _ _ w245137, sub_div, div_self w788170]
      rw [e, map_div₀, w206190, div_one]
      exact (key s hs hs1 w344415).1
    have e : g / (algebraMap _ F κ * z ^ k) =
        g / (aeval z L / z ^ m) * (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k)) := by
      rw [div_mul_div_comm, mul_comm g, mul_div_mul_left _ _ w788170]
    rw [e]
    exact w525438 _ hA (hk s hs hs1 w344415)
  refine ⟨w047994, ?_⟩
  obtain ⟨w525533, w169478, w456038, w578897⟩ := w047994
  intro κ k s0 hs0 w411156 w311232 w532320 s hs hs1 w344415
  have hw0 := w573381 0 s0 hs0
  have hw := w573381 0 s hs
  have w333658 : z ≠ 0 := by
    intro h
    have e := w254905 hw0 hs0.2.1
    rw [h, Valuation.map_zero] at e
    exact ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs0.2.1)) e.symm
  have hκ : κ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at w532320
    exact lt_irrefl _ w532320
  have hq : g / (algebraMap _ F κ * z ^ k) =
      g / (algebraMap _ F w525533 * z ^ w456038) * (algebraMap _ F (w525533 / κ) * z ^ (w456038 - k)) := by
    have h1 : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
    have h2 : algebraMap _ F w525533 ≠ 0 := (_root_.map_ne_zero _).mpr w169478
    have h3 : z ^ k ≠ 0 := zpow_ne_zero _ w333658
    have h4 : z ^ w456038 ≠ 0 := zpow_ne_zero _ w333658
    rw [zpow_sub₀ w333658, map_div₀]
    field_simp
  have w055743 := w578897 s0 hs0 w411156 w311232
  have w623420 : v 0 s0 (g / (algebraMap _ F w525533 * z ^ w456038)) = 1 := by
    have := Valuation.map_eq_of_sub_lt (v 0 s0) (x := 1)
      (y := g / (algebraMap _ F w525533 * z ^ w456038)) (by rw [Valuation.map_one]; exact w055743)
    rwa [Valuation.map_one] at this
  have w094685 : v 0 s0 (algebraMap _ F (w525533 / κ) * z ^ (w456038 - k) - 1) < 1 := by
    have e : g / (algebraMap _ F w525533 * z ^ w456038) *
        (algebraMap _ F (w525533 / κ) * z ^ (w456038 - k) - 1) =
        (g / (algebraMap _ F κ * z ^ k) - 1) - (g / (algebraMap _ F w525533 * z ^ w456038) - 1) := by
      rw [hq]
      ring
    have e2 := congrArg (v 0 s0) e
    rw [Valuation.map_mul, w623420, one_mul] at e2
    rw [e2, sub_eq_add_neg]
    refine Valuation.map_add_lt _ w532320 ?_
    rw [Valuation.map_neg]
    exact w055743
  have w011973 := w254905 hw0 hs0.2.1
  have w248102 : algebraMap _ F s0 ≠ 0 := (_root_.map_ne_zero _).mpr hs0.2.1
  have hj : w456038 - k = 0 := by
    rcases lt_trichotomy (w456038 - k) 0 with hneg | w579418 | hpos
    · exfalso
      obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : (algebraMap _ F (w525533 / κ) * z ^ (w456038 - k) - 1) * z ^ j =
          -aeval (z / algebraMap _ F s0) (C (s0 ^ j) * X ^ j - C (w525533 / κ)) := by
        rw [hj, zpow_neg, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow]
        field_simp
        ring
      have hc := w499051 hw0 (C (s0 ^ j) * X ^ j - C (w525533 / κ)) j (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero]
        exact pow_ne_zero _ hs0.2.1)
      rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero, map_pow,
        Valuation.map_pow, ← w011973, ← Valuation.map_pow] at hc
      have e2 := congrArg (v 0 s0) e
      rw [Valuation.map_neg, Valuation.map_mul] at e2
      rw [← e2] at hc
      have w004750 : v 0 s0 (z ^ j) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ w333658)
      have := mul_le_mul' (le_of_lt w094685) (le_refl (v 0 s0 (z ^ j)))
      rw [one_mul] at this
      have hle := le_antisymm this hc
      have w860464 : v 0 s0 (algebraMap _ F (w525533 / κ) * z ^ (w456038 - k) - 1) = 1 := by
        have := mul_right_cancel₀ w004750 (hle.trans (one_mul _).symm)
        exact this
      rw [w860464] at w094685
      exact lt_irrefl _ w094685
    · exact w579418
    · exfalso
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : algebraMap _ F (w525533 / κ) * z ^ (w456038 - k) - 1 =
          aeval (z / algebraMap _ F s0) (C (w525533 / κ * s0 ^ j) * X ^ j - 1) := by
        rw [hj, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow, map_one]
        field_simp
      have hc := w499051 hw0 (C (w525533 / κ * s0 ^ j) * X ^ j - 1) 0 (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero]
        norm_num)
      rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero, zero_sub,
        map_neg, Valuation.map_neg, map_one, Valuation.map_one, ← e] at hc
      exact absurd w094685 (not_lt.mpr hc)
  rw [hj, zpow_zero, mul_one] at hq w094685
  rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub] at w094685
  have hn : ‖w525533 / κ - 1‖ < 1 := by
    by_contra hcon
    have := w803830 hw0.1 hw0.2.1 (not_lt.mp hcon)
    exact absurd w094685 (not_lt.mpr this)
  have hqs : v 0 s (algebraMap _ F (w525533 / κ) - 1) < 1 := by
    rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub]
    exact w440848 hw.1 hw.2.1 hn
  rw [hq]
  exact w525438 _ (w578897 s hs hs1 w344415) hqs

end w707923

theorem w289946 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) {a : PadicAlgCl p} (ha : w231743 c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, w668408 c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ w875373 (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ w875373 (u a g)) - 1) < 1 := by
  exact w707923.w739233 hE w573381 hu ha g hg

theorem w146353 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F)
    (hg : ∀ b, w231743 c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : w668408 c a ρ) (hσ : w668408 c a σ)
    (w322423 : ‖σ‖ ≤ ‖ρ‖) (w660186 : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  exact w707923.w201308 hE w573381 hu g hg hρ hσ w322423 w660186

theorem w145220 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ : PadicAlgCl p} (hρ : w668408 c 0 ρ)
    (h0 : ∀ b, w231743 c b → ‖b‖ = ‖ρ‖ → w875373 (u b g) = 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < ‖ρ‖ := by
    right
    have h := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at h
  obtain ⟨⟨κ, hκ, k, w264725⟩, -⟩ := w707923.w020828 hE w573381 hu g hg
    (norm_pos_iff.mpr hρ.2.1) le_rfl hρ.2.2.1 hc (fun b hb h1 h2 => h0 b hb (le_antisymm h2 h1))
  exact ⟨κ, hκ, k, w264725 ρ hρ le_rfl le_rfl⟩

theorem w031972 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : v961944 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ))
    (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ σ : PadicAlgCl p} (hρ : w668408 c 0 ρ) (hσ : w668408 c 0 σ)
    (h0 : ∀ b, w231743 c b → min ‖ρ‖ ‖σ‖ ≤ ‖b‖ → ‖b‖ ≤ max ‖ρ‖ ‖σ‖ → w875373 (u b g) = 0)
    {κ : PadicAlgCl p} {k : ℤ} (hk : v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1) :
    v 0 σ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < min ‖ρ‖ ‖σ‖ := by
    right
    have h1 := hρ.2.2.2
    have h2 := hσ.2.2.2
    rw [norm_zero, max_eq_right (norm_nonneg _)] at h1 h2
    exact lt_min h1 h2
  obtain ⟨-, w592256⟩ := w707923.w020828 hE w573381 hu g hg
    (lt_min (norm_pos_iff.mpr hρ.2.1) (norm_pos_iff.mpr hσ.2.1)) min_le_max
    (max_lt hρ.2.2.1 hσ.2.2.1) hc h0
  exact w592256 κ k ρ hρ (min_le_left _ _) (le_max_left _ _) hk σ hσ (min_le_right _ _)
    (le_max_right _ _)

theorem w707923 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) (hu : ∀ a, w231743 c a → w240037 z η a (u a)) (h : F) (hh : h ≠ 0) (h0 : ∀ a, w231743 c a → w875373 (u a h) = 0) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, w668408 c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, w231743 c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1 := by
  have v1 : ∀ (w : Valuation F Γ) (x : F), w (x - 1) < 1 → w x = 1 := by
    intro w x hx
    have := w.map_add_eq_of_lt_left (x := 1) (y := x - 1) (by rwa [w.map_one])
    rwa [add_sub_cancel, w.map_one] at this
  have hι : ∀ t : PadicAlgCl p, t ≠ 0 → algebraMap _ F t ≠ 0 := fun t ht =>
    (_root_.map_ne_zero _).mpr ht
  have w916319 : ∀ b, w231743 c b → ∀ t : PadicAlgCl p, t ≠ 0 → u b (algebraMap _ F t) = 1 := fun b hb t ht =>
    w480587 ((Valuation.ne_zero_iff _).mpr (hι t ht)) ((hu b hb).1.1 _) ((hu b hb).1.2 t)
  have w986091 : ∀ b, w231743 c b → b ≠ 0 → u b z = 1 := by
    intro b hb w055743
    have w713276 : u b (z - algebraMap _ F b) ≠ 0 := by
      intro h1
      have := (hu b hb).2.1
      rw [h1] at this
      simp [w875373] at this
    have hlt := w577093 w713276 ((hu b hb).1.1 _) (by rw [(hu b hb).2.1]; exact one_pos)
    rw [← w916319 b hb b w055743] at hlt
    have := (u b).map_add_eq_of_lt_left (x := algebraMap _ F b) (y := z - algebraMap _ F b) hlt
    rwa [add_sub_cancel, w916319 b hb b w055743] at this
  have hzρ : ∀ ρ, w668408 c 0 ρ → v 0 ρ z = v 0 ρ (algebraMap _ F ρ) := by
    intro ρ hρ
    have := (w573381 0 ρ hρ).2.2.1 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι ρ hρ.2.1))]
      at this
    exact this
  have hz : z ≠ 0 := by
    obtain ⟨w873201, w401770⟩ := w234287 (p := p) hE.thin
    intro w333658
    have := hzρ w873201 w401770
    rw [w333658, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr (hι w873201 w401770.2.1) this.symm
  obtain ⟨w873201, w401770⟩ := w234287 (p := p) hE.thin
  obtain ⟨κ, hκ, k, hk⟩ := w145220 hE w573381 hu h hh w401770 (fun b hb _ => h0 b hb)
  have w264725 : ∀ ρ, w668408 c 0 ρ → v 0 ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 :=
    fun ρ hρ => w031972 hE w573381 hu h hh w401770 hρ (fun b hb _ _ => h0 b hb) hk
  have w532320 : c = 0 → k = 0 := by
    intro hc
    have w096747 : w231743 c 0 := ⟨by simp, Or.inl hc⟩
    obtain ⟨κ', hκ', r, hr, hg, -⟩ := w289946 hE w573381 hu w096747 h hh
    rw [h0 0 w096747, zpow_zero, mul_one] at hg
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < min r 1 → ‖κ'‖ = ‖κ‖ * ‖ρ‖ ^ k := by
      intro ρ w401770 hρr
      have hA : w668408 c 0 ρ := ⟨Or.inr rfl, w401770, lt_of_lt_of_le hρr (min_le_right _ _),
        by simp [hc, norm_pos_iff.mpr w401770]⟩
      have e1 := v1 _ _ (hg ρ hA (lt_of_lt_of_le hρr (min_le_left _ _)))
      have e2 := v1 _ _ (w264725 ρ hA)
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))] at e1
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr
        (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz)))] at e2
      rw [e1, map_mul, map_zpow₀, hzρ ρ hA, ← map_zpow₀, ← map_mul, ← map_zpow₀ (algebraMap _ F),
        ← map_mul] at e2
      have w694113 := congrArg w553964 e2
      rw [(w573381 0 ρ hA).2.1, (w573381 0 ρ hA).2.1, norm_mul, norm_zpow] at w694113
      exact Real.log_injOn_pos (norm_pos_iff.mpr hκ')
        (mul_pos (norm_pos_iff.mpr hκ) (zpow_pos (norm_pos_iff.mpr w401770) _)) w694113
    obtain ⟨w288486, w984677, h1b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
    obtain ⟨w468430, w536068, h2b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) w984677
    have w456038 := key w288486 (norm_pos_iff.mp w984677) h1b
    have w475049 := key w468430 (norm_pos_iff.mp w536068) (lt_trans h2b h1b)
    rw [w456038] at w475049
    have w303567 : ‖w288486‖ ^ k = ‖w468430‖ ^ k := mul_left_cancel₀ (norm_ne_zero_iff.mpr hκ) w475049
    by_contra w578897
    exact absurd ((zpow_left_inj₀ w984677.le w536068.le w578897).mp w303567) (ne_of_gt h2b)
  have hf : ∀ b, w231743 c b → u b (h / (algebraMap _ F κ * z ^ k)) = 1 := by
    intro b hb
    have w108786 : u b h = 1 :=
      w480587 ((Valuation.ne_zero_iff _).mpr hh) ((hu b hb).1.1 _) (h0 b hb)
    have w769121 : u b z ^ k = 1 := by
      by_cases w055743 : b = 0
      · have hc : c = 0 := by
          rcases hb.2 with hc | hc
          · exact hc
          · rw [w055743, norm_zero] at hc
            exact absurd hc (not_lt.mpr (norm_nonneg _))
        rw [w532320 hc, zpow_zero]
      · rw [w986091 b hb w055743, one_zpow]
    rw [map_div₀, map_mul, map_zpow₀, w108786, w916319 b hb κ hκ, w769121, mul_one, div_one]
  have hdisc : ∀ a ρ, w668408 c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    intro a ρ ha
    by_cases w870350 : ‖a‖ ≤ ‖ρ‖
    · have hA : w668408 c 0 ρ := ⟨Or.inr rfl, ha.2.1, ha.2.2.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_lt_of_le ha.2.2.2 (max_le w870350 le_rfl)⟩
      rw [w357663 hE ha hA rfl (by simpa using w870350) (w573381 a ρ ha) (w573381 0 ρ hA)]
      exact w264725 ρ hA
    · rw [not_le] at w870350
      have w713276 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at w870350
        exact absurd w870350 (not_lt.mpr (norm_nonneg _))
      have ha0 : w231743 c a := ha.1.resolve_right w713276
      have hca : ‖c‖ < ‖a‖ := by
        rcases ha0.2 with hc | hc
        · rw [hc, norm_zero]
          exact norm_pos_iff.mpr w713276
        · exact hc
      have hAa : w668408 c a a := ⟨Or.inl ha0, w713276, ha0.1, by rwa [max_self]⟩
      have w671926 : w668408 c 0 a := ⟨Or.inr rfl, w713276, ha0.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact hca⟩
      have hmax := w146353 hE w573381 hu (h / (algebraMap _ F κ * z ^ k) - 1)
        (fun b hb => le_trans (Valuation.map_sub _ _ _) (by rw [hf b hb, map_one, max_self]))
        hAa ha w870350.le (Or.inr ⟨w870350, le_rfl⟩)
      rw [w357663 hE hAa w671926 rfl (by simp) (w573381 a a hAa) (w573381 0 a w671926)] at hmax
      exact lt_of_le_of_lt hmax (w264725 a w671926)
  refine ⟨κ, hκ, k, hdisc, ?_⟩
  intro a ha
  have w029106 : h / (algebraMap _ F κ * z ^ k) ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz))
  have w088828 : w875373 (u a (h / (algebraMap _ F κ * z ^ k))) = 0 := by
    rw [hf a ha]
    exact w034169
  obtain ⟨κ', hκ', r, hr, w247319, hgu⟩ := w289946 hE w573381 hu ha _ w029106
  rw [w088828, zpow_zero, mul_one] at w247319 hgu
  obtain ⟨ρ, w653026, w337119⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
  have w401770 : ρ ≠ 0 := norm_pos_iff.mp w653026
  have hA : w668408 c a ρ := ⟨Or.inl ha, w401770, lt_of_lt_of_le w337119 (min_le_right _ _), by
    rcases ha.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_of_lt_of_le w653026 (le_max_right _ _)
    · exact lt_of_lt_of_le hc (le_max_left _ _)⟩
  have e1 := w247319 ρ hA (lt_of_lt_of_le w337119 (min_le_left _ _))
  have e2 := hdisc a ρ hA
  have hvf := v1 _ _ e2
  have w337109 : v a ρ (algebraMap _ F κ') = 1 := by
    have w694113 := v1 _ _ e1
    rw [Valuation.map_div, hvf, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))]
      at w694113
    exact w694113.symm
  have w759487 : h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' =
      algebraMap _ F κ' * (h / (algebraMap _ F κ * z ^ k) / algebraMap _ F κ' - 1) := by
    field_simp [hι κ' hκ']
  refine ⟨κ' - 1, ?_, ?_⟩
  · by_cases ht : κ' - 1 = 0
    · rw [ht, norm_zero]
      exact one_pos
    have hlt : v a ρ (algebraMap _ F (κ' - 1)) < 1 := by
      have w033666 : algebraMap _ F (κ' - 1) = (h / (algebraMap _ F κ * z ^ k) - 1) -
          (h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ') := by
        rw [map_sub, map_one]
        ring
      rw [w033666]
      apply Valuation.map_sub_lt _ e2
      rw [w759487, map_mul, w337109, one_mul]
      exact e1
    have hn : v a ρ (algebraMap _ F (κ' - 1)) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hι _ ht)
    rw [w078509 hn ((w573381 a ρ hA).1 _), (w573381 a ρ hA).2.1] at hlt
    exact (Real.log_neg_iff (norm_pos_iff.mpr ht)).mp hlt
  · have w574061 : h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F (κ' - 1) =
        h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' := by
      rw [map_sub, map_one]
      ring
    rw [w574061, w759487, map_mul, w916319 a ha κ' hκ', one_mul]
    exact hgu

theorem w942055 {γ : Γ} (h0 : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem w534488 : w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem w519270 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.snd_add]
  ring

theorem w456825 (x : Γ) : w875373 x⁻¹ = -w875373 x := by
  by_cases hx : x = 0
  · subst hx
    simp [w875373]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_inv,
    ofLex_neg, Prod.snd_neg, neg_neg]

theorem w632152 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp [w534488]
  | succ n ih =>
    rw [pow_succ, w519270 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w554946 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  rw [w942055 h0, hl, ho, neg_zero]
  rfl

theorem w571366 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  rw [w942055 h0, hl]
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, by simp only; omega⟩

theorem w788187 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a b : PadicAlgCl p} {u : Valuation F Γ} (hu : w240037 z η b u) (hab : a ≠ b) :
    u (z - algebraMap _ F a) = 1 := by
  have h1 : u (algebraMap _ F (b - a)) = 1 := by
    apply w554946
    · exact (Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hab.symm))
    · exact hu.1.1 _
    · exact hu.1.2 _
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h2 := hu.2.1
    rw [h] at h2
    simp [w875373] at h2
  have h2 : u (z - algebraMap _ F b) < 1 :=
    w571366 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have h3 : z - algebraMap _ F a = algebraMap _ F (b - a) + (z - algebraMap _ F b) := by
    rw [map_sub]
    ring
  rw [h3, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

theorem w353520 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (w573381 : ∀ a ρ, w668408 c a ρ → w360382 z η a ρ (v a ρ)) (hu : ∀ a, w231743 c a → w240037 z η a (u a))
    (hfin : ∀ g : F, g ≠ 0 → {a | w231743 c a ∧ w875373 (u a g) ≠ 0}.Finite)
    (hunit : ∀ h : F, h ≠ 0 → (∀ a, w231743 c a → w875373 (u a h) = 0) →
      ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, w668408 c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, w231743 c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1) :
    ∀ g, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      (∀ a ρ, w668408 c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
      ∀ a, w231743 c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (g * aeval z Q / aeval z P - 1 - algebraMap _ F t) < 1 := by
  intro g hg
  have hz : ∀ a : PadicAlgCl p, z - algebraMap _ F a ≠ 0 := fun a h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have w260390 : z ≠ 0 := hE.free.ne_zero
  let S := (hfin g hg).toFinset
  let P0 : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (w875373 (u a g)).toNat
  let w828684 : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (-w875373 (u a g)).toNat
  have hP0 : aeval z P0 = ∏ a ∈ S, (z - algebraMap _ F a) ^ (w875373 (u a g)).toNat := by
    simp [P0, map_prod]
  have w307765 : aeval z w828684 = ∏ a ∈ S, (z - algebraMap _ F a) ^ (-w875373 (u a g)).toNat := by
    simp [w828684, map_prod]
  have w541754 : aeval z P0 ≠ 0 := by
    rw [hP0]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have w940878 : aeval z w828684 ≠ 0 := by
    rw [w307765]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hfac : ∀ b, w231743 c b → ∀ n : PadicAlgCl p → ℕ, (b ∉ S → n b = 0) →
      u b (∏ a ∈ S, (z - algebraMap _ F a) ^ n a) = u b (z - algebraMap _ F b) ^ n b := by
    intro b hb n hn
    rw [map_prod, Finset.prod_eq_single b]
    · rw [map_pow]
    · intro a _ hab
      rw [map_pow, w788187 (hu b hb) hab, one_pow]
    · intro w418262
      rw [hn w418262, pow_zero, map_one]
  set hq := g * aeval z w828684 / aeval z P0 with w072005
  have w190203 : hq ≠ 0 := div_ne_zero (mul_ne_zero hg w940878) w541754
  have w088828 : ∀ b, w231743 c b → w875373 (u b hq) = 0 := by
    intro b hb
    have w418262 : b ∉ S → w875373 (u b g) = 0 := fun w418262 => by
      by_contra w713276
      exact w418262 ((hfin g hg).mem_toFinset.mpr ⟨hb, w713276⟩)
    have hπ : u b (z - algebraMap _ F b) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hz b)
    have w237831 : w875373 (u b (z - algebraMap _ F b)) = 1 := (hu b hb).2.1
    have hg0 : u b g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    rw [w072005, Valuation.map_div, Valuation.map_mul, hP0, w307765,
      hfac b hb (fun a => (w875373 (u a g)).toNat) (fun h => by simp [w418262 h]),
      hfac b hb (fun a => (-w875373 (u a g)).toNat) (fun h => by simp [w418262 h]), div_eq_mul_inv,
      w519270 (mul_ne_zero hg0 (pow_ne_zero _ hπ)) (inv_ne_zero (pow_ne_zero _ hπ)),
      w519270 hg0 (pow_ne_zero _ hπ), w456825, w632152 hπ,
      w632152 hπ, w237831]
    omega
  obtain ⟨κ, hκ, k, h1, h2⟩ := hunit hq w190203 w088828
  refine ⟨C κ * X ^ k.toNat * P0, w828684 * X ^ (-k).toNat, ?_⟩
  have w336326 : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have w579332 : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
    have hk : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk]
    rw [zpow_sub₀ w260390, zpow_natCast, zpow_natCast]
  have key : g * aeval z (w828684 * X ^ (-k).toNat) / aeval z (C κ * X ^ k.toNat * P0) =
      hq / (algebraMap _ F κ * z ^ k) := by
    rw [w579332, w072005]
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    field_simp
  rw [key]
  exact ⟨h1, h2⟩

end w710159

theorem w710159 : v088177 := by
  intro p _ F _ _ D z c η Φ hE
  obtain ⟨w873201, w401770⟩ := w710159.w234287 (p := p) hE.thin
  let v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ := fun a ρ =>
    if h : w668408 c a ρ then Classical.choose (w710159.w998107 hE h)
    else Classical.choose (w710159.w998107 hE w401770)
  have w573381 : ∀ a ρ, w668408 c a ρ → w710159.w360382 z η a ρ (v a ρ) := fun a ρ h => by
    simp only [v, dif_pos h]
    exact Classical.choose_spec (w710159.w998107 hE h)
  have w961853 : ∀ a ρ, ¬ w668408 c a ρ → v a ρ = v 0 w873201 := fun a ρ h => by
    simp only [v, dif_neg h, dif_pos w401770]
  let u : PadicAlgCl p → Valuation F Γ := fun a =>
    if h : w231743 c a then Classical.choose (w710159.w466291 hE h) else v 0 w873201
  have hu : ∀ a, w231743 c a → w710159.w240037 z η a (u a) := fun a h => by
    simp only [u, dif_pos h]
    exact Classical.choose_spec (w710159.w466291 hE h)
  refine ⟨{
      v := v
      u := u
      thin := hE.thin
      real := ?_
      «norm» := ?_
      w290733 := fun a ρ h P => (w573381 a ρ h).2.2.1 P
      w118672 := fun a ρ b σ ha hb hr hab =>
        w710159.w357663 hE ha hb hr hab (w573381 a ρ ha) (w573381 b σ hb)
      place := fun a h => ⟨(hu a h).1, (hu a h).2.1⟩
      split := w710159.w353520 hE w573381 hu (fun g hg => w710159.w862604 hE hu g hg)
        (fun h hh h0 => w710159.w707923 hE w573381 hu h hh h0)
      dense := fun a ρ h => w710159.w435791 hE h (w573381 a ρ h)
      w994276 := fun a ρ h => w710159.w628880 hE h (w573381 a ρ h) D }, ?_⟩
  · intro a ρ g
    by_cases h : w668408 c a ρ
    · exact (w573381 a ρ h).1 g
    · rw [w961853 a ρ h]
      exact (w573381 0 w873201 w401770).1 g
  · intro a ρ t
    by_cases h : w668408 c a ρ
    · exact (w573381 a ρ h).2.1 t
    · rw [w961853 a ρ h]
      exact (w573381 0 w873201 w401770).2.1 t
  · exact ⟨fun a ρ h => (w573381 a ρ h).2.2.2, fun a h => (hu a h).2.2,
      fun a u' t ha hu' h1 ht h2 g => w710159.w045753 hE ha hu' h1 ht h2 (hu a ha) g⟩

end w439130.w057554
