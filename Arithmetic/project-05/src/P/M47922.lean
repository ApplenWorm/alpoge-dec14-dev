module
public import P.M90933
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial AdmissibleAbsValues

namespace w618655
open w439130.V.w618655

private lemma w818412 {F : Type*} [Field F] {p : Polynomial F} {a : F}
    (ha : p.eval a = 0) :
    p.leadingCoeff * a ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at ha
  linear_combination ha

private lemma w166667 {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0)
    {a : F} (ha : p.eval a = 0) : 0 < p.natDegree :=
  Polynomial.natDegree_pos_of_eval₂_root hp (RingHom.id F) ha fun _ h ↦ h

private lemma w717043 {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0) :
    v (p.leadingCoeff * a) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
  have w800715 : 0 ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) :=
    Finset.sum_nonneg fun k _ ↦ v.nonneg _
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, map_mul]
  have hc := v.nonneg p.leadingCoeff
  rcases le_or_gt (v a) 1 with w350689 | w350689
  · nlinarith [v.nonneg a]
  have hd := w166667 hp ha
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤
      (∑ k ∈ Finset.range p.natDegree, v (p.coeff k)) * v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [w818412 ha, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k * a ^ k) := v.sum_le _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) * v a ^ (p.natDegree - 1) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ w350689.le (by have := Finset.mem_range.mp hk; omega)) (v.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  have w462571 : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [w462571, ← mul_assoc] at hsum
  have := le_of_mul_le_mul_right hsum (by positivity)
  linarith

private lemma w883263 {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (w573381 : IsNonarchimedean v) {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0)
    (hcoeff : ∀ k, v (p.coeff k) ≤ 1) :
    v (p.leadingCoeff * a) ≤ 1 := by
  have hc1 : v p.leadingCoeff ≤ 1 := by simpa [Polynomial.coeff_natDegree] using hcoeff p.natDegree
  have hc := v.nonneg p.leadingCoeff
  rw [map_mul]
  rcases le_or_gt (v a) 1 with w350689 | w350689
  · nlinarith [v.nonneg a]
  have hd := w166667 hp ha
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤ v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [w818412 ha, AbsoluteValue.map_neg]
      _ ≤ ⨆ k : Finset.range p.natDegree, v (p.coeff k * a ^ (k : ℕ)) := w573381.apply_sum_le
      _ ≤ _ := by
          have : Nonempty (Finset.range p.natDegree) := ⟨⟨0, Finset.mem_range.mpr hd⟩⟩
          refine ciSup_le fun k ↦ ?_
          have hk := Finset.mem_range.mp k.2
          rw [map_mul, map_pow]
          calc v (p.coeff k) * v a ^ (k : ℕ) ≤ 1 * v a ^ (p.natDegree - 1) :=
                mul_le_mul (hcoeff k) (pow_le_pow_right₀ w350689.le (by omega)) (by positivity)
                  zero_le_one
            _ = _ := one_mul _
  have w462571 : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [w462571, ← mul_assoc] at hsum
  exact le_of_mul_le_mul_right (by simpa using hsum) (by positivity)

private lemma w669056 {σ F : Type} [IsEmpty σ] [Field F] {g : ℕ} {a : F}
    {y : σ → F} (h : w536890 g fun o : Option σ ↦ o.elim a y) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval a q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ g := by
  classical
  obtain ⟨H, hH, ⟨-, w690706⟩, w627908⟩ := h
  let f : Option σ → Unit := fun _ ↦ ()
  have hf : Function.Injective f := by
    intro o o' _
    rcases o with _ | s
    · rcases o' with _ | s'
      · rfl
      · exact isEmptyElim s'
    · exact isEmptyElim s
  refine ⟨uniqueAlgEquiv ℤ Unit (rename f H), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr
      ((map_ne_zero_iff _ (rename_injective f hf)).mpr hH)
  · rw [Polynomial.aeval_def, eval₂_uniqueAlgEquiv (a := fun _ ↦ a), ← MvPolynomial.aeval_def,
      aeval_rename]
    have w990265 : ((fun _ ↦ a) ∘ f) = fun o : Option σ ↦ o.elim a y := by
      funext o
      rcases o with _ | s
      · rfl
      · exact isEmptyElim s
    rw [w990265]
    exact w627908
  · calc ∑ k ∈ Finset.range _, ((uniqueAlgEquiv ℤ Unit (rename f H)).coeff k).natAbs
          = ∑ s ∈ (Finset.range _).image (Finsupp.single ()), ((rename f H).coeff s).natAbs := by
            rw [Finset.sum_image fun k _ k' _ hk ↦ Finsupp.single_injective () hk]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_uniqueAlgEquiv]
      _ ≤ ∑ s ∈ (rename f H).support, ((rename f H).coeff s).natAbs :=
            Finset.sum_le_sum_of_ne_zero fun s _ hs ↦
              mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, Int.natAbs_zero])
      _ ≤ 2 ^ g := (w097468 f H).trans w690706

private lemma w348026 {F : Type*} [Field F] [CharZero F] {q : Polynomial ℤ}
    (hq : q ≠ 0) {a : F} (ha : Polynomial.aeval a q = 0) {B : ℝ}
    (hB : ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k).natAbs : ℝ) ≤ B)
    (v : AbsoluteValue F ℝ) :
    (v ((q.leadingCoeff : F) * a) ≤ B ∧ v (q.leadingCoeff : F) ≤ B) ∧
      (IsNonarchimedean v → v ((q.leadingCoeff : F) * a) ≤ 1 ∧ v (q.leadingCoeff : F) ≤ 1) := by
  set p := q.map (algebraMap ℤ F) with w218842
  have hinj : Function.Injective (algebraMap ℤ F) := RingHom.injective_int _
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hq
  have hpa : p.eval a = 0 := by rw [w218842, Polynomial.eval_map_algebraMap, ha]
  have w795580 : p.natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective hinj q
  have hcoeff : ∀ k, p.coeff k = (q.coeff k : F) := fun k ↦ by simp [w218842]
  have hlc : p.leadingCoeff = (q.leadingCoeff : F) := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, w795580, hcoeff]
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) ≤ B := by
    rw [w795580]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hB
    rw [hcoeff, ← v.apply_natAbs_eq]
    exact v.apply_nat_le_self _
  have hc : v p.leadingCoeff ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range p.natDegree) ↦ v.nonneg (p.coeff k)
    linarith
  rw [← hlc]
  refine ⟨⟨(w717043 v hp hpa).trans hsum, hc.trans hsum⟩, fun w573381 ↦ ?_⟩
  have w901452 : ∀ k, v (p.coeff k) ≤ 1 := fun k ↦ by
    rw [hcoeff]
    exact w573381.apply_intCast_le_one (by simp) v.map_one (fun b ↦ v.map_neg b)
  exact ⟨w883263 w573381 hp hpa w901452,
    by simpa [Polynomial.coeff_natDegree] using w901452 p.natDegree⟩

theorem w352093 {G : ℕ → ℕ} (w468319 : v074912.v961944 G) {ι F : Type}
    [Fintype ι] [Field F] [NumberField F] {ρ : ι → MvPolynomial ι ℤ} {x : ι → F}
    {m : ℕ} (hx : w991101 ∅ ρ x) (hρ : ∀ i, v992012 m (ρ i)) (hcard : Fintype.card ι ≤ m) :
    logHeight x ≤ (Fintype.card ι * G m : ℕ) * Module.finrank ℚ F := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, logHeight_zero]
    positivity
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨i₀⟩
  have : IsEmpty (∅ : Finset ι) := ⟨fun t ↦ Finset.notMem_empty _ t.2⟩
  have w432456 : ∀ l, ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval (x l) q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ G m := fun l ↦
    w669056 (w468319 m ι F ∅ ρ x hcard (fun i _ ↦ hρ i) hx l)
  choose q hq w255491 w913611 using w432456
  set B : ℝ := 2 ^ G m with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  let c : ι → F := fun l ↦ ((q l).leadingCoeff : F)
  have hc : ∀ l, c l ≠ 0 := fun l ↦
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hq l))
  have w700477 := fun l ↦
    w348026 (hq l) (w255491 l) (B := B) (by rw [hB]; exact_mod_cast w913611 l)
  set C := ∏ l, c l
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hc l
  have hsplit : ∀ (v : AbsoluteValue F ℝ) i,
      v ((C • x) i) = v (c i * x i) * ∏ l ∈ Finset.univ.erase i, v (c l) := by
    intro v i
    have w690237 : C = c i * ∏ l ∈ Finset.univ.erase i, c l :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)).symm
    rw [Pi.smul_apply, smul_eq_mul, w690237, ← map_prod, ← map_mul]
    congr 1
    ring
  have w075085 : ∀ v : AbsoluteValue F ℝ, ⨆ i, v ((C • x) i) ≤ B ^ Fintype.card ι := by
    intro v
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    calc _ ≤ B * ∏ l ∈ Finset.univ.erase i, B :=
          mul_le_mul (w700477 i v).1.1
            (Finset.prod_le_prod₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ (w700477 l v).1.2)
            (Finset.prod_nonneg fun l _ ↦ v.nonneg _) (by positivity)
      _ = B ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  have w518826 : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v ((C • x) i) ≤ 1 := by
    intro v w573381
    have w865778 := isNonarchimedean v w573381
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    exact (mul_le_mul ((w700477 i v).2 w865778).1
      (Finset.prod_le_one₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ ((w700477 l v).2 w865778).2)
      (Finset.prod_nonneg fun l _ ↦ v.nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfin : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val ((C • x) i) ≤ 1 := by
    by_cases hf :
        Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val ((C • x) i)
    · rw [finprod_eq_prod _ hf]
      exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ ↦ w518826 v.val v.prop
    · rw [finprod_of_infinite_mulSupport hf]
  have hmul : mulHeight x ≤ (B ^ Fintype.card ι) ^ totalWeight F := by
    rw [← mulHeight_smul_eq_mulHeight x hC, Height.mulHeight_eq (smul_ne_zero hC hx0)]
    calc _ ≤ (archAbsVal.map fun _ ↦ B ^ Fintype.card ι).prod * 1 :=
          mul_le_mul
            (Multiset.prod_map_le_prod_map₀ _ _
              (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ w075085 v)
            hfin (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (Multiset.prod_map_nonneg fun v _ ↦ by positivity)
      _ = _ := by rw [mul_one, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have w463900 := Real.log_le_log (mulHeight_pos x) hmul
  rw [hB, Real.log_pow, Real.log_pow, Real.log_pow, totalWeight_eq_finrank] at w463900
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [logHeight_eq_log_mulHeight]
  refine w463900.trans ?_
  calc _ = ((Module.finrank ℚ F : ℝ) * Fintype.card ι * G m) * Real.log 2 := by ring
    _ ≤ ((Module.finrank ℚ F : ℝ) * Fintype.card ι * G m) * 1 :=
        mul_le_mul_of_nonneg_left w203211 (by positivity)
    _ = _ := by push_cast; ring

end w618655

end w387988.w607049
