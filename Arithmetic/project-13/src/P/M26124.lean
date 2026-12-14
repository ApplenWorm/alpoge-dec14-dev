import P.M12801
import P.M23272
import P.M83655

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973)

section w363142
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def w724118 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) a

private def w415130 (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    v129527 K dep →ₐ[K] Polynomial (v129527 K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def v452367 (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    w300491 p ν (v129527 K fun _ : ν ⊕ ν => m + 1) :=
  fun i => w317477 p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + w317477 p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def w502063 (m : ℕ) (K σ ν : Type) [Field K] :
    (v129527 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] v129527 (v129527 K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem w615456 [Fact p.Prime] {κ : Type} (a : v174850 fun _ : κ => m + 1) :
    v957260 p 1 a * (p : ℝ) ^ m = w724118 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_apply, w724118, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have w573381 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem w188697 {κ : Type} {t k : ℕ} {M : v129527 K fun _ : κ => m + 1}
    (hM : M ∈ w360719 p (fun _ : κ => m + 1) K 1 t ⊓ w271546 p (fun _ : κ => m + 1) K 1 k)
    {a : v174850 fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ w724118 p _ a ∧ w724118 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ v957260 p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : v957260 p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := w615456 (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem w146536 {κ : Type} {k : ℕ} {a : v174850 fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ w724118 p _ a) (h2 : w724118 p _ a ≤ k * p ^ m) :
    monomial a c ∈ w360719 p (fun _ : κ => m + 1) K 1 1 ⊓ w271546 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := w615456 (p := p) a
  have w860464 : (1 : ℝ) * (p : ℝ) ^ m ≤ v957260 p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : v957260 p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right w860464 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem w489880 {κ : Type} {dep : κ → ℕ} (b : v174850 dep) (c : K) :
    w415130 p K dep (monomial b c) =
      Polynomial.monomial (w724118 p dep b) (monomial b c) := by
  classical
  rw [w415130, aeval_monomial, monomial_eq, w724118, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem w212045 {κ : Type} {dep : κ → ℕ} (P : v129527 K dep) (e : ℕ)
    (a : v174850 dep) :
    ((w415130 p K dep P).coeff e).coeff a = if w724118 p dep a =
        e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [w489880, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : w724118 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem w767356 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (w415130 p K dep).toRingHom (w317477 p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (w317477 p dep K l) := by
  ext n
  rw [w548559.w704070, WittVector.map_coeff, WittVector.map_coeff]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w415130]
    erw [aeval_X]
  · simp

private theorem w880458 {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : v973332 dep => p ^ v.1.2)
      ((w317477 p dep K l + w317477 p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : w415130 p K dep ((w317477 p dep K l + w317477 p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((w317477 p dep K l + w317477 p dep K l').coeff j) := by
    have h := WittVector.map_coeff (w415130 p K dep).toRingHom (w317477 p dep K l + w317477 p dep K l') j
    rw [map_add, w767356, w767356, ← mul_add, ← map_add,
      w548559.w704070, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := w212045 (p := p) ((w317477 p dep K l + w317477 p dep K l').coeff j)
    (w724118 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra w713276
  rw [if_neg fun h' => w713276 (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem w781132 {ν : Type} (a : v174850 fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : v973332 fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (v452367 p m K ν) (monomial a c)) (w724118 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, w724118, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (w880458 _ _ _ _).pow _

private theorem w132499 {ν : Type} {M : w007973 K (m + 1) ν}
    {b : v174850 fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (v452367 p m K ν) M).support) :
    ∃ a ∈ M.support, w724118 p _ b = w724118 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, w781132 a _ w713276⟩

private theorem w292022 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : v174850 fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : v174850 fun _ : σ ⊕ ν => m + 1) (a : v174850 fun _ : ν => m + 1),
      w502063 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      w724118 p _ b = w724118 p _ a + ∑ i, w731930 p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [w724118, w731930]⟩ ?_
  rintro ⟨⟨i | i, j⟩, w573381⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), w573381⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, w502063]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [w724118, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), w573381⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, w502063]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [w724118, w731930, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : v973332 (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), w573381⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem w204803 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : v174850 fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : v174850 fun _ : σ ⊕ ν => m + 1) (a : v174850 fun _ : ν => m + 1),
      w502063 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      w724118 p _ b = w724118 p _ a + ∑ i, w731930 p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := w292022 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : v129527 K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem w916550 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : w007973 K (m + 1) ν}
    (hM : M ∈ w360719 p (fun _ : ν => m + 1) K 1 t ⊓ w271546 p (fun _ : ν => m + 1) K 1 k)
    (I : v174850 fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, w731930 p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (w502063 m K σ ν (ev K _ (v452367 p m K ν) M)).coeff I ∈
      w360719 p (fun _ : ν => m + 1) K 1 1 ⊓ w271546 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (v452367 p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := w204803 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with w743437
  · subst w743437
    obtain ⟨a', ha', hwa⟩ := w132499 (p := p) hb
    obtain ⟨h1, h2⟩ := w188697 hM ha'
    have e1 : w724118 p _ a + ∑ i, w731930 p I' (Sum.inr i) = w724118 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, w731930 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact w146536 _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem w452463 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have w722735 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, w722735])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end w363142

theorem w040463 : w512360 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (v129527 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] v129527 S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (w502063 m K σ ν) with hχ
  have w990265 : ∀ v : v973332 fun _ : ν => m + 1,
      χ ((v452367 p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((v452367 p m K ν i).coeff j) =
      (WittVector.map C (r i) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((v452367 p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (v452367 p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, v452367, map_add]
    refine w452463 j (fun j' w112884 => ?_) (fun j' w112884 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [w317477, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, w502063]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [w317477, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, w502063]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (v452367 p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext w990265]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (w916550 hM I hI)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

namespace w676377

private lemma w329194 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma v364035 (hS : v748001.w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    w714333 p K n w a * w714333 p K n w b ≤ w714333 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma w369561 (hS : v748001.w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * w714333 p K n w a * w714333 p K n w b ≤ A * w714333 p K n w c := by
  rw [mul_assoc]
  exact w329194 le_rfl ((v364035 hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma w984463 (hS : v748001.w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * w714333 p K n w a ⊔ R ≤ (A ⊔ R) * w714333 p K n w a := by
  refine sup_le (w329194 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma w796526 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : w130144 p K n w c a) (hc : c ≤ c') : w130144 p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma w501016 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma w986399 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := w501016 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end w676377

open w676377 in
theorem w936916 : w676377 := by
  intro hS hU hW hTop hCS w184031 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk w285542
    hj₁ w448920
  set R := w573508 p m k ρ z
  set J := w714333 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have w855329 : ∀ I' : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, w731930 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (w578634 p m z.x (P.w046266 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := w184031 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (w448920 (j + 1) (by omega) (by omega)) I' hI' hn
      exact w329194 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have w655721 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [w655721, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk w285542 hI' hn
      have hcs : P.w046266 z (j : ℕ) = P.w046266 z s := by rw [w655721]
      rw [hcs]
      have h' := w329194 (w984463 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine w369561 hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ w731930 p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ w271546 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.w113122.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, w130144 p K (m + 1) w (g : ℝ) (P.v761929 z j l a) := by
      intro l a
      unfold w308973.v761929
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact w796526 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact w796526 hS h (by positivity)
    have hcols : ∀ l a, w130144 p K (m + 1) w ((g + g : ℕ) : ℝ) (P.w046266 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have w494155 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.w623496
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.w046266 z j) w _ I i (by omega)
          (by have := hc.size; have := hc.w147500; omega) w494155 hQ hc.w287860
      hcols w285542 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := w329194 (w329194 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine w369561 hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have w432260 := hc.degree_lt
    exact_mod_cast w986399 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := w501016 ha4 hba
      refine Submodule.mem_sup_right (w329194 le_rfl (hmono ?_) (w855329 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have w791765 : w135607 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        w329194 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (w285542 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk w791765 w855329 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.v493246 z (some j) f)).1
      have hb := w501016 ha4 hba
      refine sup_le_sup (w329194 le_rfl (hE ?_)) (w369561 hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end w439130.w078010

end

namespace w439130.w078010

namespace w784114

theorem w811752 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    w821661 d n L ≤ w821661 d n L' := by
  unfold w821661 w281435
  gcongr

end w784114

theorem w942959 : w784114 := by
  intro d n s
  induction s with
  | zero => intro L; simp [w799444]
  | succ s ih =>
    intro L
    have hL : L + w694436 d + s * w694436 d = L + (s + 1) * w694436 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (w784114.w811752 d n (by omega))
    · simpa [hL] using ih (L + w694436 d)

end w439130.w078010
