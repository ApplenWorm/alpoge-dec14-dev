module
public import P.M52403
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

namespace w168079

private lemma w566132 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma w269795 {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι'] [Nonempty ι'] {e : ℕ} (p : ι' → MvPolynomial ι ℤ)
    (hp : ∀ j, ∑ s ∈ (p j).support, ((p j).coeff s).natAbs ≤ 2 ^ e) :
    mulHeightBound (fun j ↦ map (Int.castRingHom K) (p j)) ≤ (2 ^ e : ℝ) ^ totalWeight K := by
  have hsupp (j : ι') : (map (Int.castRingHom K) (p j)).support = (p j).support :=
    support_map_of_injective _ Int.cast_injective
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (map (Int.castRingHom K) (p j)).support,
        v.val ((map (Int.castRingHom K) (p j)).coeff s)) 1 = 1 := by
    refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun s ↦ ?_) zero_le_one).trans
      ciSup_const
    simpa [coeff_map] using (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) v.val.map_one v.val.map_neg (n := (p j).coeff s)
  rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
  calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (2 ^ e : ℝ)).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
        change ∑ s ∈ (map (Int.castRingHom K) (p j)).support,
          v ((map (Int.castRingHom K) (p j)).coeff s) ≤ _
        rw [hsupp]
        calc _ ≤ ∑ s ∈ (p j).support, (((p j).coeff s).natAbs : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ by simpa [coeff_map] using w566132 v _
          _ ≤ 2 ^ e := by exact_mod_cast hp j
    _ = _ := by simp [totalWeight]

theorem w400299 {g n : ℕ} {E F : Type} [Fintype E] [Field F] (H : E → Fin g → F)
    (w477261 : Submodule.span F (Set.range H) = ⊤) {Ψ : MvPolynomial (Fin n × Fin g) F} (hΨ : Ψ ≠ 0) :
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin n × E) F) ≠ 0 := by
  have hS (j : Fin g) : ∃ c : E → F, ∑ e, c e • H e = Pi.single j 1 :=
    (Submodule.mem_span_range_iff_exists_fun F).1 (w477261 ▸ Submodule.mem_top)
  choose S hS using hS
  have w637352 (i j : Fin g) : ∑ e, H e i * S j e = if i = j then 1 else 0 := by
    have := congrFun (hS j) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have key : (fun q : Fin n × Fin g => aeval (fun p : Fin n × E => ∑ j, C (S j p.2) * X (p.1, j))
      (∑ e, C (H e q.2) * X (q.1, e) : MvPolynomial (Fin n × E) F)) = X := by
    funext q
    rw [map_sum]
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc _ = ∑ j, C (∑ e, H e q.2 * S j e) * X (q.1, j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [C_mul]
          ring
      _ = X q := by
          simp only [w637352]
          rw [Finset.sum_eq_single q.2 (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp),
            if_pos rfl, map_one, one_mul]
  intro h0
  apply hΨ
  have := congrArg (aeval (fun p : Fin n × E => ∑ j, C (S j p.2) * X (p.1, j))) h0
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, key, aeval_X_left_apply] at this
  exact this

theorem w983903 {G G' : ℕ → ℕ} (h : Lift G G') (s d : ℕ) :
    Real.log (2 ^ (G s * d)) ≤ G' s * d := by
  rw [Real.log_pow]
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have w391614 : (G s : ℝ) ≤ G' s := by exact_mod_cast h.le (i := 1) (by simp) (by norm_num)
  push_cast
  calc (G s : ℝ) * d * Real.log 2 ≤ (G s * d) * 1 := mul_le_mul_of_nonneg_left w463900 (by positivity)
    _ ≤ G' s * d := by rw [mul_one]; exact mul_le_mul_of_nonneg_right w391614 (by positivity)

end w168079

open w168079 in
public theorem w577388 : w168079 := by
  intro G G' hG hCF s g k E τ F _ _ _ _ _ _ H B col A hcard hsym hind w477261 N hrank hpos
  obtain ⟨hk, Ψ, hΨ, hhom, hQ⟩ := hCF s g k E τ F H B col hcard hsym hind w477261 hrank
  set P : MvPolynomial (Fin (4 * g ^ 4) × E) F := aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ
  have hP0 : P ≠ 0 := w400299 H w477261 hΨ
  have hA : A ≤ w913095 P := hpos Ψ hΨ hhom
  set π := w368697 N col
  have hπ : π ≠ 0 := hrank.1
  set c : P.support → F := fun m => P.coeff m
  obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 hP0
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨⟨m₀, mem_support_iff.2 hm₀⟩, hm₀⟩
  obtain ⟨I₀, hI₀⟩ := Function.ne_iff.1 hπ
  choose Q w640500 hQb w931161 using hQ
  have hvol : v542752 B H ≠ 0 := by
    intro h0
    have h1 := w931161 I₀ I₀ m₀
    have hz : aeval (0 : (τ → E × E) → F) (Q I₀ I₀ m₀) = 0 := by
      rw [show (0 : (τ → E × E) → F) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq,
        (w640500 I₀ I₀ m₀).coeff_eq_zero (by simp; omega), map_zero]
    rw [h0, hz] at h1
    exact mul_ne_zero (mul_ne_zero hI₀ hI₀) hm₀ h1
  refine ⟨hvol, ?_⟩
  have w527515 : (fun a : (Fin k → E) × (Fin k → E) => π a.1 * π a.2) ≠ 0 :=
    Function.ne_iff.2 ⟨(I₀, I₀), mul_ne_zero hI₀ hI₀⟩
  have hw : logHeight (fun j : ((Fin k → E) × (Fin k → E)) × P.support => π j.1.1 * π j.1.2 * c j.2) =
      2 * logHeight π + logHeight c := by
    rw [logHeight_fun_mul_eq w527515 hc, logHeight_fun_mul_eq hπ hπ, two_mul]
  set q : ((Fin k → E) × (Fin k → E)) × P.support → MvPolynomial (τ → E × E) F :=
    fun j => map (Int.castRingHom F) (Q j.1.1 j.1.2 j.2) with w072005
  have w348626 : ∀ j, (q j).IsHomogeneous k := fun j => (w640500 _ _ _).map _
  have w000881 := logHeight_eval_le w348626 (v542752 B H)
  have w933906 : (fun j => (q j).eval (v542752 B H)) =
      fun j : ((Fin k → E) × (Fin k → E)) × P.support => π j.1.1 * π j.1.2 * c j.2 := by
    funext j
    rw [show π j.1.1 * π j.1.2 * c j.2 = aeval (v542752 B H) (Q j.1.1 j.1.2 j.2) from w931161 _ _ _]
    rw [w072005, eval_map, aeval_def, algebraMap_int_eq]
  rw [w933906, hw] at w000881
  have : Nonempty (((Fin k → E) × (Fin k → E)) × P.support) := ⟨((I₀, I₀), ⟨m₀, mem_support_iff.2 hm₀⟩)⟩
  have hB := w269795 (K := F) (fun j : ((Fin k → E) × (Fin k → E)) × P.support => Q j.1.1 j.1.2 j.2)
    fun j => (hQb _ _ _).2
  have hbound : Real.log (max (mulHeightBound q) 1) ≤ G' s * finrank ℚ F := by
    rw [← totalWeight_eq_finrank F]
    refine (Real.log_le_log (by positivity) (max_le ?_ (one_le_pow₀ one_le_two))).trans
      (w983903 hG s (totalWeight F))
    simpa [← pow_mul] using hB
  have w970366 : A ≤ logHeight c := hA
  linarith
