import P.M88058

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

variable {K L Γ R : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

section op
variable (δ : Derivation ℤ L L) {Λ : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : Valuation L Γ}

theorem w860846 (p : ℕ × ℕ) (a : L) : aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (C (p.1 : ℤ) * X - C (p.2 : ℤ)) a = p.1 * δ a - p.2 * a := by simp
theorem w040673 (a : L) : w026565 δ ∅ a = a := by simp [w026565]
theorem w466887 (hp : p ∉ Λ) (a : L) : w026565 δ (insert p Λ) a = p.1 * δ (w026565 δ Λ a) - p.2 * w026565 δ Λ a := by
  rw [← w860846, w026565, Finset.prod_insert hp, map_mul]; rfl
theorem w782732 (hp : p ∉ Λ) (a : L) : w026565 δ (insert p Λ) a = w026565 δ Λ (p.1 * δ a - p.2 * a) := by
  rw [← w860846, w026565, Finset.prod_insert hp, mul_comm, map_mul]; rfl
theorem w217356 (S : L → Prop) (h : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) (Λ : Finset (ℕ × ℕ)) {a : L}
    (ha : S a) : S (w026565 δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rwa [w040673]
  | insert p Λ hp ih => rw [w466887 δ hp]; exact h _ _ _ ih
theorem w648725 {c : L} (hc : δ c = 0) (Λ : Finset (ℕ × ℕ)) (a : L) : w026565 δ Λ (c * a) = c * w026565 δ Λ a := by
  induction Λ using Finset.induction_on with
  | empty => rw [w040673, w040673]
  | insert p Λ hp ih => rw [w466887 δ hp, w466887 δ hp, ih, δ.leibniz, hc, smul_zero, smul_eq_mul]; ring
theorem w862795 (g : L ≃ₐ[K] L) (hg : ∀ a, δ (g a) = g (δ a)) (Λ : Finset (ℕ × ℕ)) (a : L) :
    w026565 δ Λ (g a) = g (w026565 δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rw [w040673, w040673]
  | insert p Λ hp ih => simp only [w466887 δ hp, ih, hg, map_sub, map_mul, map_natCast]
theorem w548363 (v : Valuation L Γ) (n : ℕ) (a : L) : v (n * a) ≤ v a := by
  rw [v.map_mul]; exact mul_le_of_le_one_left' (w868482 v n)
theorem w582434 (hL : ∀ a, v (δ a) ≤ v a) (Λ : Finset (ℕ × ℕ)) (a : L) : v (w026565 δ Λ a) ≤ v a :=
  w217356 δ (fun x => v x ≤ v a) (fun x e m hx => v.map_sub_le ((w548363 v e _).trans ((hL x).trans hx))
    ((w548363 v m _).trans hx)) Λ le_rfl

def w156585 (N k : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.range (N * k)).filter fun p => p.2 < p.1 * k
theorem w864356 {N k e m : ℕ} : (e, m) ∈ w156585 N k ↔ 1 ≤ e ∧ e ≤ N ∧ m < e * k := by
  simp only [w156585, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.trans_le (Nat.mul_le_mul_right k h.2.1)⟩, h.2.2⟩⟩
theorem w971530 (N k : ℕ) : (w156585 N k).card ≤ N * (N * k) := by
  refine (Finset.card_filter_le _ _).trans ?_; simp

theorem v930162.v847465 [Algebra.IsAlgebraic K L] {q : K} (h : v930162 v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (S : L → Prop)
    (hS : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) {N : ℕ} (hN : ∀ a, S a → (minpoly K a).natDegree ≤ N) (k : ℕ)
    {a : L} (ha : S a) (h1 : v a ≤ 1) : v (w026565 δ (w156585 N k) a) ≤ v (algebraMap K L q) ^ k := by
  set z := algebraMap K L q
  have w333658 : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ (Λ : Finset (ℕ × ℕ)) (a : L), S a → v a ≤ 1 →
      (∀ p ∈ w156585 N k, v z ^ p.2 ≤ v a ^ p.1 → p ∈ Λ) → v (w026565 δ Λ a) ≤ v z ^ k := by
    intro Λ
    induction Λ using Finset.strongInductionOn with
    | _ Λ ih =>
      intro a ha h1 hΛ
      by_cases hk : v a ≤ v z ^ k
      · exact (w582434 δ hL Λ a).trans hk
      have h0 : a ≠ 0 := by rintro rfl; simp at hk
      obtain ⟨e, m, he, w681963, hm⟩ := h.v121985 (Algebra.IsIntegral.isIntegral a) h0
      have hm0 : 0 ≤ m := (zpow_le_one_iff_right_of_lt_one₀ h.v585129 h.lt).1 (hm ▸ pow_le_one₀ zero_le h1)
      have hs := congrArg v (w511927 δ h0 w333658 e m)
      have hu := w613763 w333658 hm
      lift m to ℕ using hm0
      rw [v.map_mul, v.map_mul _ (_ - _), hu, one_mul, hz, div_self w333658, mul_one, Int.cast_natCast] at hs
      rw [zpow_natCast] at hm
      have hlt : v (e * δ a - m * a) < v a := by
        rw [← hs]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 (v.ne_zero_iff.2 h0)) (hL' _ hu.le)
      have w062960 : m < e * k := by
        have := pow_lt_pow_left₀ (not_le.1 hk) zero_le (show e ≠ 0 by omega)
        rw [hm, ← pow_mul, mul_comm] at this
        exact (pow_lt_pow_iff_right_of_lt_one₀ h.v585129 h.lt).1 this
      have hp : (e, m) ∈ Λ := hΛ _ (w864356.2 ⟨he, w681963.trans (hN a ha), w062960⟩) hm.ge
      rw [← Finset.insert_erase hp, w782732 δ (Finset.notMem_erase _ _)]
      refine ih _ (Finset.erase_ssubset hp) _ (hS a e m ha) (hlt.le.trans h1) fun p hp' l =>
        Finset.mem_erase.2 ⟨?_, hΛ p hp' (l.trans (pow_le_pow_left' hlt.le _))⟩
      rintro rfl
      exact absurd (pow_lt_pow_left₀ hlt zero_le (show e ≠ 0 by omega)) (not_lt.2 (hm ▸ l))
  exact key _ a ha h1 fun p hp _ => hp

theorem w600705 {z : L} (w333658 : z ≠ 0) (hz : δ z = z) (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1)
    (k : ℕ) (Λ : Finset (ℕ × ℕ)) {s : L} (hs : v s ≤ v z ^ k) :
    v (w026565 δ Λ s - ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L) * s) < v z ^ k := by
  have hp0 : 0 < v z ^ k := pow_pos (zero_lt_iff.2 (v.ne_zero_iff.2 w333658)) k
  have w579332 : δ (z ^ k) = k * z ^ k := by
    induction k with
    | zero => simp
    | succ k _ => rw [δ.leibniz_pow, hz]; simp [pow_succ]
  have step : ∀ x, v x ≤ v z ^ k → v (δ x - k * x) < v z ^ k := fun x hx => by
    obtain ⟨x', rfl⟩ : ∃ x', x = z ^ k * x' := ⟨x / z ^ k, by field_simp⟩
    rw [v.map_mul, v.map_pow] at hx
    have e : δ (z ^ k * x') - k * (z ^ k * x') = z ^ k * δ x' := by
      rw [δ.leibniz, w579332, smul_eq_mul, smul_eq_mul]; ring
    rw [e, v.map_mul, v.map_pow]
    exact mul_lt_of_lt_one_right hp0 (hL' _ ((mul_le_iff_le_one_right hp0).1 hx))
  induction Λ using Finset.induction_on with
  | empty => simpa [w040673] using hp0
  | insert p Λ hp ih =>
    rw [w466887 δ hp, Finset.prod_insert hp, Int.cast_mul]
    set n : L := ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L)
    have e : p.1 * δ (w026565 δ Λ s) - p.2 * w026565 δ Λ s - (((p.1 : ℤ) * k - p.2 : ℤ) : L) * n * s =
        p.1 * (δ (w026565 δ Λ s) - k * w026565 δ Λ s) + (((p.1 : ℤ) * k - p.2 : ℤ) : L) * (w026565 δ Λ s - n * s) := by
      push_cast; ring
    rw [e]
    refine v.map_add_lt ((w548363 v _ _).trans_lt (step _ ((w582434 δ hL Λ s).trans hs))) ?_
    rw [v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w557157 v _)) ih

theorem v930162.w018069 {q : K} (h : v930162 v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (N M : ℕ) {s : L} (h1 : v s ≤ 1) {b : K}
    (hb : v (s - algebraMap K L b) ≤ v (algebraMap K L q) ^ M)
    (hD : ∀ k < M, v (w026565 δ (w156585 N k) s) < v (algebraMap K L q) ^ k) : v s ≤ v (algebraMap K L q) ^ M := by
  set z := algebraMap K L q
  have w333658 : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ k ≤ M, v s ≤ v z ^ k := by
    intro k
    induction k with
    | zero => intro _; rwa [pow_zero]
    | succ k ih =>
      intro hk
      have h2 := v.map_sub_lt (hD k hk) (w600705 δ w333658 hz hL hL' k (w156585 N k) (ih (by omega)))
      rw [sub_sub_cancel, v.map_mul, w491578 h.nat (Finset.prod_ne_zero_iff.2 fun p hp => by
        have := (w864356 (e := p.1) (m := p.2)).1 hp
        have h3 : (p.2 : ℤ) < p.1 * k := by exact_mod_cast this.2.2
        omega), one_mul] at h2
      have h3 : v (s - algebraMap K L b) ≤ v z ^ (k + 1) := hb.trans (pow_le_pow_of_le_one zero_le h.lt.le hk)
      have h4 := v.map_sub_lt h2 (h3.trans_lt (pow_lt_pow_right_of_lt_one₀ h.v585129 h.lt (Nat.lt_succ_self k)))
      rw [sub_sub_cancel] at h4
      have h5 : v (algebraMap K L b) ≤ v z ^ (k + 1) := by
        by_cases w055743 : b = 0
        · simp [w055743]
        obtain ⟨m, hm⟩ := h.zp b w055743
        rw [hm, ← zpow_natCast] at h4 ⊢
        have := (zpow_lt_zpow_iff_right_of_lt_one₀ h.v585129 h.lt).1 h4
        exact zpow_le_zpow_right_of_le_one₀ h.v585129 h.lt.le (by push_cast; omega)
      simpa using v.map_add_le h3 h5
  exact key M le_rfl
end op

section clear
variable {j : R →+* L} [IsAlgClosed L] [Algebra.IsAlgebraic K L] [IsDomain R] [UniqueFactorizationMonoid R]

theorem w046834.clear (hF : w046834 K j) (hQ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) {a : L} {w : R} (hw : w ≠ 0)
    (h : ∀ π, Prime π → ¬ π ∣ w → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g a ∈ O) :
    ∃ n : ℕ, j.IsIntegralElem (j w ^ n * a) := by
  classical
  have ev : ∀ π ∈ (UniqueFactorizationMonoid.factors w).toFinset, ∀ᶠ n : ℕ in Filter.atTop, ∃ O, Over j π O ∧
      ∀ g : L ≃ₐ[K] L, g a * j π ^ n ∈ O := fun π hπ => by
    have hp := UniqueFactorizationMonoid.prime_of_factor π (Multiset.mem_toFinset.1 hπ)
    obtain ⟨O, hO⟩ := w190813 R L j π hF.inj hp
    obtain ⟨q, hq⟩ := hF.mem π
    have hd := hO.w739387 hF hp (fun n hn d => hp.not_isUnit (isUnit_of_dvd_unit d (hQ n hn))) hq
    refine ((Filter.eventually_all_finite ((minpoly K a).rootSet_finite L)).2 fun ρ _ => hd.v447657 ρ).mono
      fun n hn => ⟨O, hO, fun g => ?_⟩
    rw [hq, ← O.valuation_le_one_iff]
    refine hn _ (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩)
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 ev).exists
  refine ⟨n, hF.w110703 0 1 (by simpa using j.isIntegralElem_map (x := 0)) fun π hπ _ => ?_⟩
  simp only [map_mul, map_pow, hF.v905798]
  by_cases d : π ∣ w
  · obtain ⟨π', h1, h2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw hπ.irreducible d
    obtain ⟨O, hO, hg⟩ := hn π' (Multiset.mem_toFinset.2 h1)
    obtain ⟨w', rfl⟩ := h2.symm.dvd.trans d
    refine ⟨O, hO.v084743 (UniqueFactorizationMonoid.prime_of_factor π' h1) hπ h2.dvd, fun g => ?_⟩
    have := mul_mem (hg g) (pow_mem (hO w').1 n)
    convert this using 1
    rw [map_mul]; ring
  · obtain ⟨O, hO, hg⟩ := h π hπ d
    exact ⟨O, hO, fun g => mul_mem (pow_mem (hO w).1 n) (hg g)⟩
end clear

theorem v248192 {E ι : Type} [Field E] {v : Valuation L Γ} (h : ∀ n : ℕ, n ≠ 0 → v n = 1) [Finite ι] (S : E → Prop)
    (h0 : S 0) (hS : ∀ x y (m : ℕ), S x → S y → S (x - m * y)) (l : ι → E → L)
    (hl : ∀ i x y (m : ℕ), l i (x - m * y) = l i x - m * l i y) (h1 : ∀ i x, S x → v (l i x) ≤ 1) (B : Finset ι)
    (hB : ∀ i ∈ B, ∃ x, S x ∧ v (l i x) = 1) :
    ∃ y, S y ∧ (∀ i ∈ B, v (l i y) = 1) ∧ ∀ x, S x → ∃ m : ℕ, ∀ i ∈ B, v (l i (x - m * y)) = 1 := by
  classical
  have key : ∀ x y, S x → S y → ∃ m : ℕ, ∀ i, v (l i x) = 1 ∨ v (l i y) = 1 → v (l i (x - m * y)) = 1 := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := v207764 (fun i m => v (l i y) = 1 ∧ v (l i x - m * l i y) < 1)
      fun i m m' a a' => w453170 h a.1 a.2 a'.2
    refine ⟨m, fun i hi => ?_⟩
    rcases (h1 i y hy).eq_or_lt with e | e
    · exact (h1 i _ (hS x y m hx hy)).eq_or_lt.resolve_right fun a => hm i ⟨e, hl i x y m ▸ a⟩
    · have e' := hi.resolve_right e.ne
      rw [hl, v.map_sub_eq_of_lt_left (e' ▸ (w548363 v m _).trans_lt e), e']
  have : ∃ y, S y ∧ ∀ i ∈ B, v (l i y) = 1 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0, h0, by simp⟩
    | insert i B _ ih =>
      obtain ⟨y, hy, a⟩ := ih fun k hk => hB k (Finset.mem_insert_of_mem hk)
      obtain ⟨x, hx, b⟩ := hB i (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ := key x y hx hy
      exact ⟨_, hS x y m hx hy, fun k hk => hm k ((Finset.mem_insert.1 hk).imp (fun e : k = i => e ▸ b) (a k))⟩
  obtain ⟨y, hy, a⟩ := this
  exact ⟨y, hy, a, fun x hx => (key x y hx hy).imp fun m hm i hi => hm i (.inr (a i hi))⟩

section w406873
variable [CharZero L] {σ : Type} {T : σ → L}

theorem w887750 {j : R →+* L} (hj : Function.Injective j) (hm : ∀ x, j x ∈ v436134 T)
    (hT : ∀ i, T i ∈ Subfield.closure (Set.range j)) : w046834 (v436134 T) j := by
  refine ⟨hj, fun x => ⟨⟨_, hm x⟩, rfl⟩, fun b => ?_⟩
  have h1 : (b : L) ∈ Subfield.closure (Set.range j) :=
    (IntermediateField.adjoin_le_iff (T := (Subfield.closure (Set.range j)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q)).2 (Set.range_subset_iff.2 hT) b.2
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h1
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem w042532 (h : AlgebraicIndependent ℚ T) : w046834 (v436134 T) (w059768 T) :=
  w887750 (w297603 h) (w713358 _ (w176578 T)) fun i => Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

theorem w065117 (h : AlgebraicIndependent ℚ T) {i : σ} {O : ValuationSubring L} (hO : Over (w059768 T) (MvPolynomial.X i) O) :
    v930162 O.valuation (⟨T i, w176578 T i⟩ : v436134 T) :=
  hO.w739387 (w042532 h) MvPolynomial.X_prime (fun n hn d => by
    have := map_dvd MvPolynomial.constantCoeff d
    simp at this; exact hn this) (by simp)

theorem w156789 : w453838 := by
  intro n L _ _ _ T hT O a hO h0
  haveI := hT.isAlgebraic_field
  exact (w065117 hT.1 hO).v121985 (Algebra.IsIntegral.isIntegral a) h0

theorem Over.w455416 {O : ValuationSubring L} {π : MvPolynomial σ ℤ} (hO : Over (w059768 T) π O) {a : L} (h : a ∈ w455416 T) :
    a ∈ O := (w912447 _).1 (w925199.1 h) O fun x => (hO x).1

def w398963 (E : IntermediateField K L) (g : L ≃ₐ[K] L) : E →ₐ[K] L := (g : L →ₐ[K] L).comp E.val

theorem w033388 [IsAlgClosed L] [Algebra.IsAlgebraic (v436134 T) L] {E : IntermediateField (v436134 T) L} (ι : E →ₐ[v436134 T] L)
    {a : E} (h : (a : L) ∈ w455416 T) : ι a ∈ w455416 T := by
  obtain ⟨g, hg⟩ := w386903 E ι
  rw [← hg]; exact w961592 (g : L →+* L) (w521144 g) h

theorem w830990 : w437480 := by
  intro n L _ _ _ T hT O O' w216463 _ hO w494166
  classical
  haveI := hT.isAlgebraic_field
  have d := w065117 hT.1 hO
  have d' := w065117 hT.1 w494166
  by_contra hn
  have : ∀ ι : w216463 →ₐ[v436134 T] L, ∃ s : w216463, (∀ σ : w216463 →ₐ[v436134 T] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : w216463, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : w216463, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.v663963 ι).w495707 (d'.v663963 w216463.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := w925374 (K := v436134 T) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact w868482 _ m)
    have e : (((a - m)⁻¹ : w216463) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (w868482 _ m))
  choose s s1 s2 w624511 using this
  let x : w216463 := ∏ i, s i
  set N := (minpoly (v436134 T) (x : L)).natDegree
  have h1 : (x : L) ^ N / T 0 ∈ O' := w170923 (K := v436134 T) O' fun i =>
    hO.w118672 (w042532 hT.1) MvPolynomial.X_prime w494166 (v616541 O.toSubring (fun g => by
      have l : O.valuation (w398963 w216463 g x) < 1 := by
        simp only [x, map_prod]; exact w007649 (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have w079641 := d.v049081 (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, w521144, map_div₀, map_pow]
      exact div_le_one_of_le₀ w079641 zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => w624511 i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (show 0 < O'.valuation (T 0) from d'.v585129)] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem w179262 : w848034 := by
  intro n L _ _ _ T hT O w216463 _ 𝔪 f k w944744 hO hf h
  classical
  haveI := hT.isAlgebraic_field
  have d := w065117 hT.1 hO
  have : ∀ ι : w216463 →ₐ[v436134 T] L, ∃ (α : w216463) (h : (α : L) ∈ w455416 T), ⟨α, h⟩ ∉ 𝔪 ∧ ι α * ι f ∈ O := fun ι => by
    by_cases hι : ι f ∈ O
    · exact ⟨1, one_mem _, (Ideal.ne_top_iff_one _).1 w944744.ne_top, by simpa using hι⟩
    have := mt (h ι) hι
    simp only [not_forall] at this
    obtain ⟨b, hb, l, hm⟩ := this
    set N := (minpoly (v436134 T) (ι b)).natDegree
    refine ⟨b ^ (N * k), pow_mem hb _, fun e => hm (w944744.mem_of_pow_mem (N * k) e), ?_⟩
    have w079641 := d.v049081 (Algebra.IsIntegral.isIntegral _) l le_rfl
    obtain ⟨g, hg⟩ := w386903 w216463 ι
    have h3 := (O.valuation_le_one_iff _).2 (hO.w455416 (w961592 (g : L →+* L) (w521144 g) hf))
    rw [RingHom.coe_coe, map_mul, map_pow, w521144, hg, map_mul, map_pow] at h3
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_pow, pow_mul]
    exact (mul_le_mul' (pow_le_pow_left' w079641 k) le_rfl).trans h3
  choose α a1 a2 a3 using this
  have hα : ((∏ i, α i : w216463) : L) ∈ w455416 T := by rw [IntermediateField.coe_prod]; exact prod_mem fun i _ => a1 i
  refine ⟨∏ i, α i, hα, fun e => ?_, w925199.2 ((w042532 hT.1).w110703 (MvPolynomial.X 0) k ?_ fun π hπ w269440 =>
    ⟨O, hO.v084743 MvPolynomial.X_prime hπ w269440, fun g => ?_⟩)⟩
  · have e' : (⟨_, hα⟩ : w455416 T) = ∏ i, ⟨α i, a1 i⟩ := Subtype.ext (by simp)
    rw [e'] at e
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact a2 i hi
  · rw [← w925199, w576856, MvPolynomial.aeval_X, mul_left_comm]; exact mul_mem hα hf
  · change w398963 w216463 g ((∏ i, α i) * f) ∈ O
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (w398963 w216463 g)), mul_assoc, map_mul, map_mul, map_prod]
    exact mul_mem (prod_mem fun i _ => hO.w455416 (w033388 _ (a1 i))) (a3 _)
end w406873

end w810138.w250134
