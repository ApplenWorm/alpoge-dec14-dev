import P.M12411

namespace w277889

open Complex MvPolynomial

private theorem w693633 (b n : ℕ) :
    (n + 1) * (b * (2 * (b * b + b * b) * (n + 1)) ^ 3 ^ n) ≤
      (2 * b * (n + 1 + 1)) ^ 3 ^ (n + 1) := by
  rw [pow_succ' 3, pow_mul, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (n := 3 ^ n) (by positivity) _)).trans ?_
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ _
  calc (n + 1) * b * (2 * (b * b + b * b) * (n + 1)) = b ^ 3 * (4 * (n + 1) ^ 2) := by ring
    _ ≤ b ^ 3 * (8 * (n + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n ^ 3)])
    _ = _ := by ring

theorem w678006 {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, w624957 b (A r u)) {q : υ → ℂ} (hq : ∀ r, ∑ u ∈ s,
      A r u * q u = 0) {o : υ} (ho : o ∈ s)
    (w713276 : q o ≠ 0) : ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      ∀ u, w624957 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u) := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right w713276, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(w624957.w251297 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by
          positivity)), .v665726]
    push Not at hp
    obtain ⟨r₀, u₀, w407711, w074567, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem w407711, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ w407711).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ w407711).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).v480196)
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ w407711] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨w074567.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [w074567.symm, hp, hc₂], fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ w407711, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine w624957.mono ?_ (w693633 b n)
      beta_reduce
      split_ifs
      · refine (w624957.v078602 fun v w573381 =>
          (hA r₀ v (Finset.mem_of_mem_erase w573381)).mul (hc₃ v)).v480196.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ w407711).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)

private theorem w819964 {τ : Type} {P : MvPolynomial τ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n)
    {d : τ →₀ ℕ} (hd : d ∈ P.support) : d.degree = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact hP (mem_support_iff.1 hd)

theorem w797177 {τ : Type} [Fintype τ] {B : ℕ} (hτ : Fintype.card τ ≤ B + 1)
    {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (w742928 B)) : P.support.card ≤ w035161 B := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : τ =>
    Finset.range (w742928 B + 1))
    (fun (d : τ →₀ ℕ) i => d i) (fun d hd => ?_) fun _ _ _ _ k => Finsupp.ext (congrFun k)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (w819964 hP hd).symm ▸ Finsupp.le_degree i d
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hτ

private theorem w155553 {σ τ : Type} (a : τ → MvPowerSeries σ ℂ) (s : Finset (τ →₀ ℕ))
    (c : (τ →₀ ℕ) → ℂ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (aeval a (∑ u ∈ s, monomial u (c u))) =
      ∑ u ∈ s, MvPowerSeries.coeff d (aeval a (monomial u (1 : ℂ))) * c u := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_one (c u), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

theorem System.w140375 {σ ι S τ : Type} [Fintype σ] [Fintype ι] [Fintype S]
    [Fintype τ] {B : ℕ}
    (X : System σ ι S B) (w713276 : X.v439092.Nonempty) (y : τ → ι) (hτ : Fintype.card τ ≤ B + 1)
      {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (w742928 B)) (h : ∀ p ∈ X.v439092, eval (fun o => p (y o)) P = 0)
      {e : τ →₀ ℕ}
    (he : P.coeff e ≠ 0) : ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (w742928 B) ∧
      Q.coeff e ≠ 0 ∧
      (∀ d, w624957 (w410792 B) (Q.coeff d)) ∧ ∀ p ∈ X.v439092,
        eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃⟩ :=
    w678006 (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * w742928 B})
    P.support (b := (B ^ 2 * w742928 B + 2) ^ (2 * B * w742928 B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.w930249 r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (w572801 (fun o => X.w055961 r.1 (y o)) u r.2.1).mono (by
      rw [w819964 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by
        omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.w455934; omega)))
    (q := P.coeff) (fun r => by
      rw [← w155553, ← P.as_sum, ← aeval_rename,
        X.v754373 w713276 fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (w742928 B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (w819964 hP hu)
  have w734129 (d) :
    (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [w734129, ite_eq_left (mem_support_iff.2 he)], fun d => ?_, fun p hp => ?_⟩
  · rw [w734129]
    split_ifs
    · have hl := w797177 hτ hP
      refine (hc₃ d).mono
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
    · exact .v665726
  · refine (eval_rename y p _).symm.trans (X.w712243 hQ.rename_isHomogeneous (fun s d hd =>
      ?_) p hp)
    rw [aeval_rename, w155553]
    exact hc₁ (s, ⟨d, hd⟩)

end w277889

section

open w403962.w738372
namespace w277889

open MvPolynomial Height Module

private theorem v565175 {τ : Type} [Fintype τ] {P : MvPolynomial τ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) (c : ℂ)
    (x : τ → ℂ) : eval (fun o => c * x o) P = c ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ o, d o = n := by
    by_contra h
    exact mem_support_iff.1 hd (hP.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem w466963 {K κ : Type} [Field K] [Fintype κ] {P : MvPolynomial (Option κ) K}
    {n : ℕ}
    (hP : P.IsHomogeneous n) (u : K) :
    eval (fun o => o.elim u fun _ => 0) P = P.coeff (Finsupp.single none n) * u ^ n := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single none n)]
  · simp
  · intro d hd w713276
    obtain ⟨k, hk⟩ : ∃ k, d (some k) ≠ 0 := by
      by_contra! h
      refine mem_support_iff.1 hd (hP.coeff_eq_zero fun e => w713276 ?_)
      rw [Finsupp.degree_eq_sum, Fintype.sum_option] at e
      ext o
      cases o <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [hk]), mul_zero]
  · intro h
    rw [notMem_support_iff.1 h, zero_mul]

section
variable {L K κ J : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Fintype κ]
    [Fintype J]

private theorem v883496 (i : L →+* ℂ) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ R : Polynomial L, R ≠ 0 ∧ R.eval₂ i x = 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ),
      (∀ x, j (f x) = i x) ∧
      S ⊆ Set.range j := by
  let _ : Algebra L ℂ := i.toAlgebra
  have := hS.to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L S) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => IsAlgebraic.isIntegral (h x hx)
  exact ⟨IntermediateField.adjoin L S, inferInstance, NumberField.of_module_finite L _,
    algebraMap L _,
    (IntermediateField.adjoin L S).subtype, fun _ => rfl,
    fun x hx => ⟨⟨x, IntermediateField.subset_adjoin L S hx⟩, rfl⟩⟩

private theorem w446620 (f : L →+* K) {u : J → L} {w : κ → L} {c : ℝ}
    (h : logHeight (fun j => f (u j)) ≤ logHeight (fun k => f (w k)) + c * finrank ℚ K) :
    logHeight u ≤ logHeight w + c * finrank ℚ L := by
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right h2, add_div, w569378,
    w569378, mul_div_cancel_right₀ _ h2.ne'] at h
  rwa [← div_le_div_iff_of_pos_right h1, add_div, mul_div_cancel_right₀ _ h1.ne']

omit [NumberField L] [NumberField K] in
private theorem w624957.map (f : L →+* K) {n : ℕ} {z : L} (h : w624957 n z) :
    w624957 n (f z) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨l.map f, by simpa using h1, fun ζ hζ => ?_, (map_multiset_sum f l).symm⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hζ
  exact MonoidHom.isOfFinOrder f.toMonoidHom (h2 x hx)

private theorem v768555 (i : L →+* ℂ) {α : Type} [Finite α] {z : α → ℂ} {b : ℕ} (hz : ∀ a,
    w624957 b (z a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ) (x : α → K),
      (∀ y, j (f y) = i y) ∧ ∀ a, j (x a) = z a ∧ w624957 b (x a) := by
  choose l h1 h2 h3 using hz
  obtain ⟨K, _, _, f, j, hf, hj⟩ := v883496 i (S := ⋃ a, {ζ | ζ ∈ l a})
    (Set.finite_iUnion fun a => (l a).finite_toSet) fun x hx => by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 a x ha)
      exact ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [e]⟩
  have e : ∀ a, ∀ ζ ∈ l a, j (Function.invFun j ζ) = ζ := fun a ζ hζ =>
    Function.invFun_eq (hj (Set.mem_iUnion.2 ⟨a, hζ⟩))
  refine ⟨K, inferInstance, inferInstance, f, j, fun a => ((l a).map (Function.invFun j)).sum, hf,
    fun a =>
    ⟨?_, _, by simpa using h1 a, fun ζ hζ => ?_, rfl⟩⟩
  · rw [map_multiset_sum, Multiset.map_map, ← h3]
    exact congrArg _ ((Multiset.map_congr rfl (e a)).trans (Multiset.map_id' _))
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    refine (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 ?_
    exact (e a y hy).symm ▸ h2 a y hy

private theorem w269169 (i : L →+* ℂ) {P : J → MvPolynomial (Option κ) L}
    {n l b B : ℕ}
    (w513829 : Fintype.card J ≤ B) (hP : ∀ j, (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, w624957 b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval₂ i (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  obtain ⟨j₀, w095346⟩ := Function.ne_iff.1 hu
  let R : Polynomial L := eval₂ Polynomial.C
    (fun o => o.elim (Polynomial.C (u j₀)) fun k => Polynomial.X * Polynomial.C (w k)) (P j₀)
  have hR : ∀ s : ℂ, R.eval₂ i s = eval₂ i (fun o => o.elim (i (u j₀)) fun k =>
    s * i (w k)) (P j₀) := fun s => by
    rw [← Polynomial.coe_eval₂RingHom, eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext o
      cases o <;> simp only [Function.comp, Option.elim, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,
        Polynomial.eval₂_X]
  have h0 : R.eval₂ i 0 ≠ 0 := by
    rw [hR, ← eval_map]
    simp only [zero_mul]
    rw [w466963 ((hP j₀).map i), coeff_map]
    exact mul_ne_zero ((map_ne_zero i).2 (hn j₀)) (pow_ne_zero _ ((map_ne_zero i).2 w095346))
  have ht : R.eval₂ i t = 0 := (hR t).trans (h j₀)
  obtain ⟨K, _, _, f, e, hf, he⟩ := v883496 i (Set.finite_singleton t) fun x hx =>
    ⟨R, fun h => h0 (by rw [h, Polynomial.eval₂_zero]), hx ▸ ht⟩
  obtain ⟨s, rfl⟩ := he rfl
  have hs : s ≠ 0 := fun h => h0 (by rwa [h, map_zero] at ht)
  refine w446620 f ?_
  rw [← logHeight_smul_eq_logHeight (fun k => f (w k)) hs]
  refine w209817 (P := fun j => map f (P j)) w513829 (fun j => (hP j).map f)
    (fun j => by simpa [coeff_map] using hn j) (fun j =>
      (Finset.card_le_card (support_map_subset f _)).trans (hl j))
    (fun v j d => by simpa [coeff_map] using ((hb j d).map f).w958405 v) fun j => e.injective ?_
  rw [map_zero, ← h j, eval_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext hf
  · funext o
    cases o <;> simp [hf]

end

theorem w842673 {L κ J : Type} [Field L] [NumberField L] [Fintype κ] [Fintype J]
    (i : L →+* ℂ)
    {P : J → MvPolynomial (Option κ) ℂ} {n l b B : ℕ} (w513829 : Fintype.card J ≤ B) (hP : ∀ j,
      (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, w624957 b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  classical
  obtain ⟨K, _, _, f, e, x, hf, hx⟩ :=
    v768555 i (α := Σ j, (P j).support) (z := fun a => (P a.1).coeff a.2)
    fun a => hb a.1 a.2
  have lift : ∀ j, ∃ Q : MvPolynomial (Option κ) K, map e Q = P j := fun j =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨_, (hx ⟨j, d, hd⟩).1⟩
  choose Q hQ using lift
  have hc : ∀ j d, e ((Q j).coeff d) = (P j).coeff d := fun j d => by rw [← hQ, coeff_map]
  refine w446620 f (w269169 e (P := Q) (n := n) (t := t) w513829
    (fun j => .of_map e.injective (hQ j ▸ hP j)) (fun j h => hn j (by rw [← hc, h, map_zero]))
    (fun j => by rw [← support_map_of_injective _ e.injective, hQ]; exact hl j) (fun j d =>
      ?_) fun j => ?_)
  · by_cases hd : d ∈ (P j).support
    · rw [e.injective ((hc j d).trans (hx ⟨j, d, hd⟩).1.symm)]
      exact (hx ⟨j, d, hd⟩).2
    · rw [e.injective ((hc j d).trans ((notMem_support_iff.1 hd).trans (map_zero e).symm))]
      exact .v665726
  · simp only [← eval_map, hQ, hf]
    exact h j

theorem w749980 (h : w750862) : w913907 := by
  intro σ ι S κ J _ _ _ _ _ B X y f hκ w513829 hy hf L _ _ i u w p hp α β hα hu hw
  have hτ : Fintype.card (Option κ) ≤ B + 1 := by simpa using hκ
  choose G h1 h2 h3 using fun j => h σ ι S κ B X y (f j) hy (hf j)
  choose Q w456038 w475049 w303567 w824431 using fun j => X.w140375 ⟨p, hp⟩ (fun o : Option κ =>
    o.elim (f j) y) hτ
    (P := G j) (h1 j) (h3 j) (e := Finsupp.single none (w742928 B)) (h2 j)
  rw [w023460]
  refine w842673 i (t := β / α) w513829 w456038 w475049 (fun j =>
    w797177 hτ (w456038 j)) w303567 fun j => ?_
  refine mul_left_cancel₀ (pow_ne_zero (w742928 B) hα) ?_
  rw [← v565175 (w456038 j), mul_zero, ← w824431 j p hp]
  refine congrArg (fun x => eval x (Q j)) (funext fun o => ?_)
  cases o with
  | none => exact (congrFun hu j).symm
  | some k =>
    refine Eq.trans ?_ (congrFun hw k).symm
    simp only [Option.elim, Pi.smul_apply, Function.comp, smul_eq_mul]
    field_simp

theorem w993052 : Computable w023460 := by
  have hD : Computable w742928 := by
    unfold w742928
    fun_prop
  have hL : ∀ D : ℕ → ℕ, Computable D → Computable fun B => (D B + 1) ^ (B + 1) :=
    fun D _ => by fun_prop
  have hS : ∀ D E : ℕ → ℕ, Computable D → Computable E → Computable fun B =>
      E B + (2 * (B ^ 2 * D B + 2) ^ (2 * B * D B) * (E B + 1)) ^ 3 ^ E B * B :=
        fun D E _ _ => by fun_prop
  exact hS _ _ hD (hL _ hD)

end w277889

end
