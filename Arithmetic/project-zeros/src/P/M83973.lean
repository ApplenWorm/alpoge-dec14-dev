module

public import P.M06834
public import P.M78697
public import P.M08736
public import P.M33027
public import P.M44989
public import P.M78089

@[expose] public section

noncomputable section

namespace w920300.w403676.w605819

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w712040 : F.E.w492462 = k * F.w669257 := by
  show ∑ v, F.E.R v = k * F.w669257
  simp [F.w282092]

theorem w555468 (a : ℕ) (w v : Fin k) : F.E.u v (F.v749107 a w) = F.u a w v := by
  have h : F.E.w858857 v 0 0 = 1 ∧ F.E.w858857 v 0 1 = -F.node v := by
    rw [F.w448376 v]; simp [w320320]
  simp only [v746865.w494126.u, h.1, h.2, w831772.v749107, w831772.u]
  ring

theorem w625573 (a : ℕ) (w : Fin k) : IsCoprime (F.v749107 a w).1 (F.v749107 a w).2 :=
  ⟨1, -F.node w, by simp only [w831772.v749107]; ring⟩

theorem w481885 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.w932892 (v385319 (F.v749107 a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [v385319, w831772.v749107] at h2
    omega
  · have e : F.E.v957874 v (v385319 (F.v749107 a w)) = ((F.E.u v (F.v749107 a w) : ℤ) : ℚ) := by
      simp only [w904492.v999155.v957874, F.E.cast v, v746865.w494126.u, v385319, w837720, Matrix.map_apply]
      push_cast
      ring
    rw [e, w555468]
    exact_mod_cast hu w v

theorem w043521 {p : ℚ × ℚ} (hp : F.E.w932892 p) (e : ℕ) : 0 ≤ F.E.w687699 e := by
  rw [← F.E.tov999155.w371211 hp e]
  exact w322504.w847496 _

theorem w193262 (w : Fin k) :
    F.w156585 w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.w739387 w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [w831772.w739387, w831772.w313477, Polynomial.eval_prod]
  rw [w831772.w156585, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v w573381
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase w573381) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem w121969 (w : Fin k) : 0 ≤ F.w156585 w := by
  rw [w193262]
  refine Finset.sum_nonneg fun v w573381 => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase w573381) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem w084376 {H : ℕ} (hH : 1 ≤ H) (w925635 : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.w156585 w ≤ k * Real.log (2 * H) := by
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [w193262]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v w573381 => ?_
        have w713276 : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase w573381) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 w713276)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [w925635 w, w925635 v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem w488724 (d : v622112 A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.v968609 (w022620 (F.E.z v) F.w669257) := fun v => v746865.w739496 fun i => (F.E.fin v).2 _
  rw [w831772.S, d.w195057 hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : w904492.w327685 (F.E.z v) F.w669257 := F.w282092 v ▸ F.E.int v
  rw [w883580.w040759 d (F.E.fin v) hR, neg_neg, w022620, d.w296861 fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.w669257 : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.w669257 : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem w375305 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.v892529 (v385319 (F.v749107 a w))) = ∑ n : Fin (k * (2 * F.w669257)),
      -d.deg ((F.E.v892529 (v385319 (F.v749107 a w))).step ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ))) := by
  rw [w883580.w311927.w343081 d F.E (w625573 F a w) (w481885 F ha hu w)]
  have h2 : 2 * F.E.w492462 = k * (2 * F.w669257) := by rw [w712040]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.v892529 (v385319 (F.v749107 a w))).step
      ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.w669257)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.v892529 (v385319 (F.v749107 a w))).step
      ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.w669257))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.w669257) - (k * (2 * F.w669257) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem w323814 (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.v111767 c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.v111767 c n) (fun c => f (F.v111767 c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.w050790, one_smul]

end w920300.w403676.w605819
