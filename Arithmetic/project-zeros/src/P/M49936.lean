module

public import P.M62985
public import P.M56832
public import P.M35802
public import P.M78848

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w154907 (v : Fin k) : F.w739387 v ≠ 0 := by
  unfold w739387 w313477
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem w258330 (v : Fin k) :
    F.w156585 v = ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.w739387 v) : ℝ) := by
  have hu : (F.w739387 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.w154907 v)
  have h := w339620.w956688 hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.w739387 v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.w739387 v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [w156585, h, Nat.cast_natAbs, Int.cast_abs]

theorem w497156 {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ w339620.w473136 (F.w739387 v).natAbs) : padicValInt ℓ (F.w739387 v) = 0 := by
  have hu : (F.w739387 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.w154907 v)
  rw [w339620.w222257 hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem w283875 (b : ℕ) (B : ℕ → w657597 A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta w473527
  exact sub_nonneg.mpr (w322504.w168669 inf_le_left)

theorem w221868 : A.v968609 F.S :=
  v746865.w929122 fun v => by
    unfold w904492.w022620
    exact v746865.w739496 fun i => (F.E.fin v).2 _

theorem w158159 (d : v622112 A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    {B : ℕ → w657597 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).w015542) :
    1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) ≤
      A.w884184 ℓ F.v139598 F.S + ∑ v, F.w869371 ℓ v * F.delta b B v +
        ∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.w791256 ℓ hb w457901 hB hfin
  have h2 := F.w938286 ℓ hb w457901 hB hfin
  have w713276 : A.w546686 ℓ F.v139598 F.S ≠ ⊤ := v746865.w892656 (ℓ := ℓ) (d.summable F.v139598 F.S F.w221868)
  have he : ∀ v, 0 ≤ F.w869371 ℓ v := fun v => by unfold w869371; positivity
  have w055743 : 0 ≤ ∑ v, F.w869371 ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.w283875 b B v)
  have hc0 : 0 ≤ ∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => w883580.w866371 ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal w713276, ← ENNReal.ofReal_add ENNReal.toReal_nonneg w055743,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg w055743) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg w055743) hc0)] at h3
  rw [v746865.w868590 (ℓ := ℓ)]
  exact h3

theorem w717618 (d : v622112 A) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) {B : ℕ → w657597 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).w015542) :
    1 / 2 * w243430 F.w669257 b B * ∑ v, F.w156585 v - 2 * (2 * F.w669257 : ℕ) * ∑ v, F.w156585 v * F.delta b B v -
        2 * (2 * F.w669257 : ℕ) * ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
          F.w415796 v ℓ * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.v918804 F.v139598 F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => w339620.w473136 (F.w739387 v).natAbs
  have hsub : ∀ v, w339620.w473136 (F.w739387 v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => w339620.w473136 (F.w739387 v).natAbs) (Finset.mem_univ v)
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * w243430 F.w669257 b B -
      2 * ((2 * F.w669257 : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b)
  have w167635 : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) -
      ∑ v, F.w869371 ℓ v * F.delta b B v -
      ∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * w243430 F.w669257 b B) * (padicValInt ℓ (F.w739387 v) : ℝ) -
        Real.log ℓ * (F.w869371 ℓ v * F.delta b B v) -
        Real.log ℓ * (F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, w869371]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs, (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.w497156 hℓ]
    simp
  have w925635 : ∀ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs, (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ =
      1 / 2 * w243430 F.w669257 b B * F.w156585 v - 2 * ((2 * F.w669257 : ℕ) : ℝ) * (F.w156585 v * F.delta b B v) -
        2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
          F.w415796 v ℓ * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs, (padicValInt ℓ (F.w739387 v) : ℝ) * G v ℓ =
        (1 / 2 * w243430 F.w669257 b B - 2 * ((2 * F.w669257 : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.w739387 v) : ℝ)) -
        2 * ((2 * F.w669257 : ℕ) : ℝ) *
          (F.w415796 v ℓ * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, w415796]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.w258330 v]
    ring
  have hsum := v746865.w337974 (d.summable F.v139598 F.S F.w221868)
  calc _ = ∑ v, (1 / 2 * w243430 F.w669257 b B * F.w156585 v -
          2 * ((2 * F.w669257 : ℕ) : ℝ) * (F.w156585 v * F.delta b B v) -
          2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
            F.w415796 v ℓ * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) -
          ∑ v, F.w869371 ℓ v * F.delta b B v -
          ∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => w167635 ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (w925635 v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.w884184 ℓ F.v139598 F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.w158159 d ℓ hb w457901 hB hfin]) (w463900 ℓ)
    _ ≤ A.v918804 F.v139598 F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (w463900 ℓ) ENNReal.toReal_nonneg

end w831772

end w920300.w403676
