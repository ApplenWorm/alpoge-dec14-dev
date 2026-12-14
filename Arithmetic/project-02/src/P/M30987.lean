import P.M10354

noncomputable section
namespace w439130.w285463.w733139
open Module IntermediateField Polynomial

namespace w687480
variable {K L : Type} [Field K] [Field L] [Algebra K L]

variable (K) in
def S (y w : L) : Submodule K L where
  carrier := {f | ∀ W : ValuationSubring L, Over K W → (y ∈ W → f ∈ W) ∧ (y⁻¹ ∈ W → f * w ∈ W)}
  zero_mem' W _ := ⟨fun _ => zero_mem W, fun _ => by rw [zero_mul]; exact zero_mem W⟩
  add_mem' ha hb W h := ⟨fun hy => add_mem ((ha W h).1 hy) ((hb W h).1 hy), fun hy => by
    rw [add_mul]; exact add_mem ((ha W h).2 hy) ((hb W h).2 hy)⟩
  smul_mem' c f hf W h := ⟨fun hy => by rw [Algebra.smul_def]; exact mul_mem (h c) ((hf W h).1 hy), fun hy => by
    rw [Algebra.smul_def, mul_assoc]; exact mul_mem (h c) ((hf W h).2 hy)⟩

variable {y : L}

theorem mul {w w' f f' : L} (h : f ∈ S K y w) (h' : f' ∈ S K y w') : f * f' ∈ S K y (w * w') := fun W hW =>
  ⟨fun hy => mul_mem ((h W hW).1 hy) ((h' W hW).1 hy), fun hy => by
    rw [mul_mul_mul_comm]; exact mul_mem ((h W hW).2 hy) ((h' W hW).2 hy)⟩

theorem pow {w f : L} (h : f ∈ S K y w) (n : ℕ) : f ^ n ∈ S K y (w ^ n) := fun W hW =>
  ⟨fun hy => pow_mem ((h W hW).1 hy) n, fun hy => by rw [← mul_pow]; exact pow_mem ((h W hW).2 hy) n⟩

theorem v269275 (w253539 : y ≠ 0) {a e : ℕ} (h : a ≤ e) : y ^ a ∈ S K y (y⁻¹ ^ e) := fun W _ =>
  ⟨fun hy => pow_mem hy a, fun hy => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ w253539, one_pow, one_mul]
    exact pow_mem hy d⟩

theorem clear (tr : Transcendental K y) {ι : Type} [Fintype ι] (x : ι → L) (w578199 : ¬ LinearIndependent K⟮y⟯ x) :
    ∃ p : ι → K[X], (∃ i, p i ≠ 0) ∧ ∑ i, aeval y (p i) * x i = 0 := by
  obtain ⟨g, hg, i0, w802658⟩ := Fintype.not_linearIndependent_iff.1 w578199
  have rep : ∀ i, ∃ r d : K[X], d ≠ 0 ∧ (g i : L) = aeval y r / aeval y d := by
    intro i
    obtain ⟨r, d, hrd⟩ := (mem_adjoin_simple_iff (F := K) (α := y) (g i : L)).1 (g i).2
    by_cases hd : d = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hrd, hd]⟩
    · exact ⟨r, d, hd, hrd⟩
  choose r d hd hrd using rep
  have w437290 : ∀ i, aeval y (d i) ≠ 0 := fun i h => tr ⟨d i, hd i, h⟩
  classical
  let p : ι → K[X] := fun i => r i * ∏ z ∈ Finset.univ.erase i, d z
  have w622698 : ∀ i, aeval y (p i) = (g i : L) * ∏ z, aeval y (d z) := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hrd i]
    simp only [p, map_mul, map_prod]
    field_simp [w437290 i]
  have hg' : ∑ i, (g i : L) * x i = 0 := by
    simpa [Algebra.smul_def] using hg
  refine ⟨p, ⟨i0, mul_ne_zero (fun h0 => w802658 ?_) ?_⟩, ?_⟩
  · apply Subtype.ext
    simp [hrd i0, h0]
  · exact Finset.prod_ne_zero_iff.2 fun z _ => hd z
  · simp only [w622698, mul_comm _ (∏ z, _), mul_assoc]
    rw [← Finset.mul_sum, hg', mul_zero]

theorem v388482 (tr : Transcendental K y) {ι : Type} [Fintype ι] {w : L} (x : ι → L) (hx : ∀ i, x i ∈ S K y w)
    (w578199 : ¬ LinearIndependent K⟮y⟯ x) : ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ ∑ i, c i • x i ∈ S K y (w * y) := by
  classical
  have w253539 : y ≠ 0 := fun h => tr (h ▸ isAlgebraic_zero)
  obtain ⟨p, ⟨w674330, hi1⟩, hp⟩ := clear tr x w578199
  obtain ⟨i0, -, hmax⟩ := Finset.univ.exists_max_image (fun i => (p i).degree) ⟨w674330, Finset.mem_univ _⟩
  have w802658 : p i0 ≠ 0 := fun h => hi1 (by
    have := hmax w674330 (Finset.mem_univ _)
    rwa [h, degree_zero, le_bot_iff, degree_eq_bot] at this)
  set N := (p i0).natDegree
  have hN : ∀ i, (p i).natDegree < N + 1 := fun i =>
    Nat.lt_succ_of_le (natDegree_le_natDegree (hmax i (Finset.mem_univ _)))
  refine ⟨fun i => (p i).coeff N, ⟨i0, leadingCoeff_ne_zero.2 w802658⟩, fun W hW => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact ((Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)) W hW).1 hy
  · have e : (∑ i, (p i).coeff N • x i) * y ^ N =
        -∑ i, ∑ a ∈ Finset.range N, algebraMap K L ((p i).coeff a) * y ^ a * x i := by
      rw [eq_neg_iff_add_eq_zero, ← hp, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aeval_eq_sum_range' (hN i), Finset.sum_range_succ, add_mul, Finset.sum_mul, add_comm]
      simp only [Algebra.smul_def]
      ring
    have e' : (∑ i, (p i).coeff N • x i) * (w * y) = (∑ i, (p i).coeff N • x i) * y ^ N * (y * y⁻¹ ^ N * w) := by
      rw [inv_pow]
      field_simp
    rw [e', e, neg_mul, Finset.sum_mul]
    refine neg_mem (sum_mem fun i _ => ?_)
    rw [Finset.sum_mul]
    refine sum_mem fun a ha => ?_
    have h1 := (v269275 (K := K) w253539 (show a + 1 ≤ N from Finset.mem_range.1 ha) W hW).2 hy
    convert mul_mem (mul_mem (hW ((p i).coeff a)) h1) ((hx i W hW).2 hy) using 1
    ring

theorem v791119 {k : ℕ} (hy : w009020 K y k) (w : L) :
    Module.rank K (S K y w) ≤ k + Module.rank K (S K y (w * y)) := by
  obtain ⟨tr, hfin, hk⟩ := hy
  rw [← Submodule.rank_quotient_add_rank ((S K y (w * y)).submoduleOf (S K y w))]
  refine add_le_add (rank_le fun s hs => ?_) ?_
  · choose x hx using fun i : s => Submodule.Quotient.mk_surjective _ i.1
    by_contra hlt
    obtain ⟨c, ⟨i, hi⟩, hc⟩ := v388482 tr (fun i => (x i).1) (fun i => (x i).2) fun h => by
      have := h.fintype_card_le_finrank
      simp only [Fintype.card_coe] at this
      omega
    refine hi (Fintype.linearIndependent_iff.1 hs c ?_ i)
    have h0 : Submodule.mkQ ((S K y (w * y)).submoduleOf (S K y w)) (∑ i, c i • x i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change (S K y w).subtype _ ∈ S K y (w * y)
      simpa using hc
    simpa [hx] using h0
  · exact LinearMap.rank_le_of_injective ((S K y w).subtype.restrict fun _ h => h) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : S K y (w * y) => t.1) h))

theorem w135304 {k : ℕ} (hy : w009020 K y k)
    (alg : ∀ f : L, (∀ W : ValuationSubring L, Over K W → f ∈ W) → IsAlgebraic K f) (m : ℕ) :
    Module.rank K (S K y (y * y⁻¹ ^ m)) ≤ (k * m : ℕ) := by
  have w253539 : y ≠ 0 := fun h => hy.1 (h ▸ isAlgebraic_zero)
  induction m with
  | zero =>
    have : S K y (y * y⁻¹ ^ 0) = ⊥ := by
      refine eq_bot_iff.2 fun f hf => ?_
      rw [pow_zero, mul_one] at hf
      by_contra w085608
      replace w085608 : f ≠ 0 := w085608
      have h1 := alg f fun W hW => (W.mem_or_inv_mem y).elim (hf W hW).1 fun h => by
        have := mul_mem ((hf W hW).2 h) h
        rwa [mul_inv_cancel_right₀ w253539] at this
      have h2 := alg (f * y) fun W hW => (W.mem_or_inv_mem y).elim (fun h => mul_mem ((hf W hW).1 h) h) (hf W hW).2
      have h3 := h1.inv.mul h2
      rw [inv_mul_cancel_left₀ w085608] at h3
      exact hy.1 h3
    rw [this, rank_bot]
    exact zero_le
  | succ m ih =>
    have e : y * y⁻¹ ^ (m + 1) * y = y * y⁻¹ ^ m := by rw [pow_succ]; field_simp
    refine (v791119 hy _).trans ?_
    rw [e, Nat.mul_succ, add_comm (k * m), Nat.cast_add]
    exact add_le_add le_rfl ih

theorem v485831 (W : ValuationSubring L) (p : L[X]) (z : L) (hp : ∀ n, p.coeff n ∈ W) (hz : p.eval z = 0) :
    p.leadingCoeff * z ∈ W := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap W L) p).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hp n⟩, rfl⟩)
  rw [eval_map_algebraMap] at hz
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q z hz)
  rw [leadingCoeff_map_of_injective Subtype.val_injective, ← Algebra.smul_def, ← hr]
  exact r.2

theorem v796865 (tr : Transcendental K y) {z : L} {e : ℕ} {G : MvPolynomial (Fin 2) K} (w400965 : G ≠ 0)
    (hG : G.totalDegree ≤ e) (hz : MvPolynomial.aeval ![z, y] G = 0) :
    ∃ c ≠ (0 : L), c ∈ S K y (y⁻¹ ^ e) ∧ c * z ∈ S K y (y⁻¹ ^ e) := by
  have w253539 : y ≠ 0 := fun h => tr (h ▸ isAlgebraic_zero)
  let φ : MvPolynomial (Fin 2) K →ₐ[K] L[X] := MvPolynomial.aeval ![Polynomial.X, C y]
  let χ : MvPolynomial (Fin 1) K →ₐ[K] L := MvPolynomial.aeval fun _ => y
  have hχ : Function.Injective χ := algebraicIndependent_iff_injective_aeval.mp
    ((algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => y)).mpr tr)
  have e1 : φ = (mapAlgHom χ).comp (MvPolynomial.finSuccEquiv K 1) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [φ, MvPolynomial.finSuccEquiv_X_zero]
    · change _ = mapAlgHom χ (MvPolynomial.finSuccEquiv K 1 _)
      rw [MvPolynomial.finSuccEquiv_X_succ, Subsingleton.elim i 0]
      simp [φ, χ]
  have p0 : φ G ≠ 0 := by
    rw [e1]
    change mapAlgHom χ (MvPolynomial.finSuccEquiv K 1 G) ≠ 0
    rw [coe_mapAlgHom, Polynomial.map_ne_zero_iff (f := (χ : MvPolynomial (Fin 1) K →+* L)) hχ]
    exact fun h => w400965 ((MvPolynomial.finSuccEquiv K 1).map_eq_zero_iff.1 h)
  have e2 : ((aeval z : L[X] →ₐ[L] L).restrictScalars K).comp φ = MvPolynomial.aeval ![z, y] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [φ]
  have w044465 : (φ G).eval z = 0 := by
    rw [← hz, ← e2, ← coe_aeval_eq_eval]; rfl
  have pc : ∀ n, (φ G).coeff n ∈ S K y (y⁻¹ ^ e) := fun n => by
    rw [G.as_sum, map_sum, finsetSum_coeff]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm1 : m 1 ≤ e := ((MvPolynomial.monomial_le_degreeOf 1 hm).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans hG
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      ← Algebra.smul_def, coeff_smul]
    refine Submodule.smul_mem _ _ ?_
    change (Polynomial.X ^ m 0 * C y ^ m 1).coeff n ∈ _
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
    split_ifs
    · exact v269275 w253539 hm1
    · exact zero_mem _
  refine ⟨(φ G).leadingCoeff, leadingCoeff_ne_zero.2 p0, pc _, fun W hW =>
    ⟨fun hy => v485831 W _ z (fun n => (pc n W hW).1 hy) w044465, fun hy => ?_⟩⟩
  have := v485831 W (φ G * C (y⁻¹ ^ e)) z (fun n => by rw [coeff_mul_C]; exact (pc n W hW).2 hy)
    (by rw [eval_mul, w044465, zero_mul])
  rwa [leadingCoeff_mul, leadingCoeff_C, mul_right_comm] at this

end w687480

open w687480 in
theorem w687480 : w365633 := by
  intro g k n
  set e := 2 * max k n
  set D := e * k + e + 2 with hD
  refine ⟨D, fun K L _ _ _ _ y z u hy hz hu => ?_⟩
  have w253539 : y ≠ 0 := fun h => hy.1 (h ▸ isAlgebraic_zero)
  have den : ∀ z : L, w009020 K z n → ∃ c ≠ (0 : L), c ∈ S K y (y⁻¹ ^ e) ∧ c * z ∈ S K y (y⁻¹ ^ e) := fun z hz => by
    obtain ⟨G, w400965, hG, h⟩ := g.w262704 K L (max k n) ![z, y] (Fin.forall_fin_two.2
      ⟨⟨hz.1, hz.2.1, hz.2.2.trans (le_max_right _ _)⟩, ⟨hy.1, hy.2.1, hy.2.2.trans (le_max_left _ _)⟩⟩)
    exact v796865 hy.1 w400965 hG h
  obtain ⟨c, c0, hc, hcz⟩ := den z hz
  obtain ⟨d, d0, hd, hdu⟩ := den u hu
  have hk : 0 < k := by
    have := hy.2.1
    exact finrank_pos.trans_le hy.2.2
  have bound := w135304 hy (fun f => ((g.w885677 K L ⟨y, hy.1, hy.2.1⟩).2.1 f).1) (e * k + e + D + 1)
  have mem : ∀ (i : Fin D × Fin k) (a : L), d * a ∈ S K y (y⁻¹ ^ e) →
      c ^ k * d * (a * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))) ∈ S K y (y * y⁻¹ ^ (e * k + e + D + 1)) := by
    rintro ⟨i, b, hb⟩ a ha
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hb.le
    have := mul (mul (mul (pow hcz b) (pow hc r)) ha) (v269275 (K := K) w253539 i.2.le)
    rw [← pow_add, ← hr, ← pow_mul, ← pow_add, ← pow_add] at this
    have e1 : y * y⁻¹ ^ (e * k + e + D + 1) = y⁻¹ ^ (e * k + e + D) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ w253539, one_mul]
    have e2 : c ^ k = c ^ b * c ^ r := by rw [← pow_add, ← hr]
    rw [e1, e2]
    convert this using 1
    ring
  let v : (Fin D × Fin k) ⊕ (Fin D × Fin k) → S K y (y * y⁻¹ ^ (e * k + e + D + 1)) :=
    Sum.elim (fun i => ⟨_, mem i 1 (by rwa [mul_one])⟩) fun i => ⟨_, mem i u hdu⟩
  have dep : ¬ LinearIndependent K v := fun h => by
    have h1 := h.cardinal_le_rank.trans bound
    rw [Cardinal.mk_fintype, Nat.cast_le] at h1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : e * k + e + D + 1 + 1 = D + D := by omega
    have h3 : k * (e * k + e + D + 1) + k = D * k + D * k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, h2]; ring
    omega
  obtain ⟨q, hq, i0, w802658⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨fun i => -q (.inl i), fun i => q (.inr i), ?_, ?_⟩
  · rcases i0 with i | i
    · exact .inl fun h => w802658 (neg_eq_zero.1 (congrFun h i))
    · exact .inr fun h => w802658 (congrFun h i)
  · have h1 := congrArg (Submodule.subtype _) hq
    rw [map_sum, map_zero, Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h1
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k c0) d0) (sub_eq_zero.1 (Eq.trans ?_ h1))
    simp only [v279246, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, Submodule.subtype_apply, v, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg]
    ring

end w439130.w285463.w733139
