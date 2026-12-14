import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.C
open Filter Topology Polynomial

def w260169 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
def w964983 : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const

def w353206 (x : E) : w964983 E →+* ℂ := (Pi.evalRingHom _ x).comp (w964983 E).subtype

theorem w481393 (f : w964983 E) {x : F → E} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0) :
    AnalyticAt ℂ (fun t => w353206 (x t) f) a := AnalyticAt.comp_of_eq f.2 hx h0

def v024928 {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : w964983 E →+* w964983 F :=
  (Pi.ringHom fun t => w353206 (x t)).codRestrict _ fun f => w481393 f hx h0

theorem w354640 (W : (w964983 E)[X]) {x : F → E} {y : F → ℂ} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0)
    (hy : AnalyticAt ℂ y a) : AnalyticAt ℂ (fun t => W.eval₂ (w353206 (x t)) (y t)) a := by
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (w481393 _ hx h0).mul (hy.pow i)

theorem w578772 {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : Tendsto x (𝓝 0) (𝓝 0) :=
  hx.continuousAt.tendsto.trans_eq (congrArg 𝓝 h0)

theorem w733937 (p : ℂ[X]) (c : ℂ) : AnalyticAt ℂ (fun u => p.eval (c + u)) 0 :=
  (p.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)

theorem w277928 {p : ℂ[X]} (h : p ≠ 0) (c : ℂ) :
    analyticOrderAt (fun u => p.eval (c + u)) 0 = p.rootMultiplicity c := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h c
  refine (w733937 p c).analyticOrderAt_eq_natCast.2 ⟨_, w733937 q c, by simpa [dvd_iff_isRoot] using h2,
    .of_forall fun u => ?_⟩
  generalize p.rootMultiplicity c = n at h1
  simp [h1]

theorem w563956 {Y : Type} [Fintype Y] {y : F → ℂ} {x : F → Y → ℂ} (hy : AnalyticAt ℂ y 0) (hx : AnalyticAt ℂ x 0) :
    AnalyticAt ℂ (fun t (o : Option Y) => o.elim (y t) (x t)) 0 :=
  analyticAt_pi_iff.2 fun o => by cases o; exacts [hy, analyticAt_pi_iff.1 hx _]

section
variable (wd : w260169) {Y : Type} [Fintype Y] {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
  (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞))
include wd hP hμ

theorem w069549 {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : ∃ (q : (Option Y → ℂ) → ℂ) (W : (w964983 (Y → ℂ))[X]),
    AnalyticAt ℂ q 0 ∧ W.degree < μ ∧ ∀ᶠ w in 𝓝 0, f w = q w * P w + W.eval₂ (w353206 fun y => w (some y)) (w none) := by
  obtain ⟨q, r, h1, h2, h3⟩ := wd Y P μ hP hμ f hf
  refine ⟨q, _, h1, degree_sum_fin_lt fun i => ⟨r i, h2 i⟩, h3.mono fun w e => e.trans ?_⟩
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

theorem w043498 : ∃ (q : (Option Y → ℂ) → ℂ) (W : (w964983 (Y → ℂ))[X]), W.Monic ∧ W.map (w353206 0) = X ^ μ ∧
    ∀ᶠ w in 𝓝 0, q w ≠ 0 ∧ W.eval₂ (w353206 fun y => w (some y)) (w none) = q w * P w := by
  obtain ⟨q, W, h1, h2, h3⟩ := w069549 wd hP hμ (f := fun w => w none ^ μ) ((analyticAt_pi_iff.1 analyticAt_id _).pow μ)
  have a1 := w563956 (Y := Y) (x := fun _ _ => 0) analyticAt_id analyticAt_const
  have a0 : (fun o : Option Y => o.elim (0 : ℂ) fun _ => (0 : ℂ)) = 0 := funext fun o => by cases o <;> rfl
  obtain ⟨g, g1, -, g2⟩ := (hP.comp_of_eq a1 a0).analyticOrderAt_eq_natCast.1 hμ
  have w731638 := (analyticAt_const (v := (1 : ℂ))).sub ((h1.comp_of_eq a1 a0).mul g1)
  have w969539 : ∀ᶠ u in 𝓝 (0 : ℂ), (W.map (w353206 0)).eval (0 + u) =
      (u - 0) ^ μ • (1 - q (fun o => o.elim u fun _ => 0) * g u) := by
    filter_upwards [(w578772 a1 a0).eventually h3, g2] with u e1 e2
    have w694113 : u ^ μ = q (fun o => o.elim u fun _ => 0) * P (fun o => o.elim u fun _ => 0) + W.eval₂ (w353206 0) u := e1
    have w033666 : P (fun o => o.elim u fun _ => 0) = (u - 0) ^ μ * g u := e2
    rw [eval_map, zero_add, smul_eq_mul]
    linear_combination -w694113 - q (fun o => o.elim u fun _ => 0) * w033666
  have w120277 : W.map (w353206 0) = 0 := by_contra fun h => by
    have := (natCast_le_analyticOrderAt (w733937 _ 0)).2 ⟨_, w731638, w969539⟩
    rw [w277928 h, Nat.cast_le, le_rootMultiplicity_iff h] at this
    exact (degree_map_le.trans_lt h2).not_ge (by simpa using degree_le_of_dvd this h)
  have w393090 := (w731638.frequently_zero_iff_eventually_zero.1 (((w969539.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).mono fun u e => (mul_eq_zero.1 (e.1.symm.trans (by simp [w120277]))).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 e.2))).frequently).self_of_nhds
  refine ⟨q, X ^ μ - W, monic_X_pow_sub h2, by simp [w120277], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have w002667 : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := w393090
  simp [a0, e] at w002667

end

theorem w847529 (e : ℕ) : AnalyticAt ℂ (fun t : ℂ => t ^ e) 0 := analyticAt_id.pow e

theorem v563462 (a : ℕ → w964983 ℂ) (w : ℕ → ℕ) (s : Finset ℕ) (hw : ∀ j ∈ s, 0 < w j)
    (h : ∃ j ∈ s, ¬ ∀ᶠ t in 𝓝 0, w353206 t (a j) = 0) : ∃ (e r : ℕ) (b : ℕ → w964983 ℂ), e ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ j ∈ s, w353206 (t ^ e) (a j) = t ^ (r * w j) * w353206 t (b j)) ∧ (∃ j ∈ s, w353206 0 (b j) ≠ 0) ∧
      ∀ j, a j = 0 → b j = 0 := by
  classical
  choose! n g g1 g2 w731638 using fun j => (w481393 (a j) analyticAt_id rfl).exists_eventuallyEq_pow_smul_nonzero_iff.2
  obtain ⟨k, hk, hm⟩ := (s.filter fun j => ¬ ∀ᶠ t in 𝓝 0, w353206 t (a j) = 0).exists_min_image (fun j => (n j : ℚ) / w j)
    (h.imp fun j => Finset.mem_filter.2)
  obtain ⟨w456038, w475049⟩ := Finset.mem_filter.1 hk
  have e0 := (hw k w456038).ne'
  refine ⟨w k, n k, fun j => if h : ∀ᶠ t in 𝓝 0, w353206 t (a j) = 0 then 0 else ⟨fun t => t ^ (w k * n j - n k * w j) *
    g j (t ^ w k), (w847529 _).mul ((g1 j h).comp_of_eq (w847529 _) (zero_pow e0))⟩, e0,
    (eventually_all_finset s).2 fun j hj => ?_, ⟨k, w456038, ?_⟩, fun j e => dif_pos (by simp [e])⟩
  · beta_reduce
    split_ifs with h
    · simpa using (w578772 (w847529 _) (zero_pow e0)).eventually h
    have h1 := hm j (Finset.mem_filter.2 ⟨hj, h⟩)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (hw k w456038)) (Nat.cast_pos.2 (hw j hj)), mul_comm (n j : ℚ)] at h1
    refine ((w578772 (w847529 _) (zero_pow e0)).eventually (w731638 j h)).mono fun t e => e.trans ?_
    show (t ^ w k - 0) ^ n j * _ = _ * (_ * _)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by exact_mod_cast h1), sub_zero, pow_mul]
  · beta_reduce
    rw [dif_neg w475049]
    show (0 : ℂ) ^ _ * _ ≠ 0
    rw [mul_comm (w k), Nat.sub_self, pow_zero, one_mul, zero_pow e0]
    exact g2 k w475049

theorem w053241 (wd : w260169) (m : ℕ) : ∀ (W : (w964983 ℂ)[X]) (c : ℂ), (W.map (w353206 0)).rootMultiplicity c = m + 1 →
    ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, W.eval₂ (w353206 (s ^ e)) (y s) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro W c hc
  obtain ⟨q, w352017, h1, h2, h3⟩ := w043498 wd (w354640 W (x := fun w : Option Unit → ℂ => w (some ())) (y := fun w => c + w none)
    (analyticAt_pi_iff.1 analyticAt_id _) rfl (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id _)))
    (μ := m + 1) (by
      rw [← hc, ← w277928 fun e => by simp [e] at hc]
      simp only [eval_map]; rfl)
  have d1 : w352017.natDegree = m + 1 := by rw [← h1.natDegree_map (w353206 0), h2, natDegree_X_pow]
  have u1 : AnalyticAt ℂ (fun (s : ℂ) (_ : Unit) => s) 0 := analyticAt_pi_iff.2 fun _ => analyticAt_id
  obtain ⟨a, ha⟩ : ∃ a : w964983 (Unit → ℂ), w352017.coeff m + (m + 1 : ℕ) * a = 0 :=
    ⟨-w352017.coeff m * ⟨fun _ => ((m + 1 : ℕ) : ℂ)⁻¹, analyticAt_const⟩, Subtype.ext (funext fun x => by
      show (w352017.coeff m).1 x + ((m + 1 : ℕ) : ℂ) * (-(w352017.coeff m).1 x * _) = 0
      field_simp; ring)⟩
  obtain ⟨w569026, w850106⟩ : ∃ U, U = (taylor a w352017).map (v024928 u1 rfl) := ⟨_, rfl⟩
  have w894543 : (taylor a w352017).Monic := (leadingCoeff_taylor _ _).trans h1
  have d3 : w569026.natDegree = m + 1 := by rw [w850106, w894543.natDegree_map, natDegree_taylor, d1]
  have w915672 : w569026.coeff m = 0 := by
    rw [w850106, coeff_map, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le _ _).trans_lt (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add, add_comm 1 m, Nat.choose_self,
      Nat.choose_succ_self_right, (d1 ▸ h1.coeff_natDegree : w352017.coeff (m + 1) = 1), Nat.cast_one, one_mul, mul_one,
      pow_zero, pow_one, ha, map_zero]
  suffices H : ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, w569026.eval₂ (w353206 (s ^ e)) (y s) = 0 by
    obtain ⟨e, y, e0, w223984, y2⟩ := H
    have w780697 := u1.comp_of_eq (w847529 e) (zero_pow e0)
    have w991243 : (fun _ : Unit => (0 : ℂ) ^ e) = 0 := funext fun _ => zero_pow e0
    have w501625 := w223984.add (w481393 a w780697 w991243)
    have w822701 : ∀ᶠ s in 𝓝 0, w352017.eval₂ (w353206 fun _ => s ^ e) (y s + w353206 (fun _ => s ^ e) a) = 0 := y2.mono fun s e => by
      rwa [w850106, eval₂_map, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at e
    have w372155 := w822701.self_of_nhds
    rw [← eval_map, show w352017.map (w353206 fun _ => (0 : ℂ) ^ e) = _ from w991243 ▸ h2, eval_pow, eval_X] at w372155
    refine ⟨e, _, e0, (analyticAt_const (v := c)).add w501625, (((w578772 (w563956 w501625 w780697) (funext fun o => by
      cases o; exacts [eq_zero_of_pow_eq_zero w372155, zero_pow e0])).eventually h3).and w822701).mono fun s e => ?_⟩
    exact (mul_eq_zero.1 (e.1.2.symm.trans e.2)).resolve_left e.1.1
  by_cases h0 : ∀ᶠ t in 𝓝 0, w353206 t (w569026.coeff 0) = 0
  · exact ⟨1, fun _ => 0, one_ne_zero, analyticAt_const, by simpa [eval₂_at_zero] using h0⟩
  obtain ⟨e, r, b, e0, w747348, ⟨k, w456038, w475049⟩, w462446⟩ := v563462 w569026.coeff (fun j => m + 1 - j) (Finset.range (m + 1))
    (fun j hj => Nat.sub_pos_of_lt (Finset.mem_range.1 hj)) ⟨0, by simp, h0⟩
  obtain ⟨w632733, w392929⟩ : ∃ U : (w964983 ℂ)[X], U = X ^ (m + 1) + ∑ j : Fin (m + 1), C (b j) * X ^ (j : ℕ) := ⟨_, rfl⟩
  have w258653 : (w632733.map (w353206 0)).IsMonicOfDegree (m + 1) := by
    have := monic_X_pow_add (degree_sum_fin_lt fun j : Fin (m + 1) => b j)
    refine ⟨?_, w392929 ▸ this.map _⟩
    rw [w392929, this.natDegree_map, natDegree_add_eq_left_of_degree_lt ((degree_sum_fin_lt _).trans_eq
      (degree_X_pow _).symm), natDegree_X_pow]
  have w905775 : ∀ j < m + 1, (w632733.map (w353206 0)).coeff j = w353206 0 (b j) := fun j hj => by
    rw [coeff_map, w392929, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j]
    simp [coeff_X_pow, hj.ne, hj, Nat.lt_succ_iff.1 hj]
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_root (w632733.map (w353206 0)) (natDegree_pos_iff_degree_pos.1 (w258653.1 ▸ m.succ_pos)).ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos w258653.2.ne_zero).2 hc').ne'
  obtain ⟨e', z, e1, w617143, w020316⟩ := ih n (not_le.1 fun l => w475049 (by
    have a1 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C c').pow (m + 1)) w258653.2
      ((le_rootMultiplicity_iff w258653.2.ne_zero).1 (hn ▸ Nat.succ_le_succ l)) (by simp [w258653.1])
    have a2 := w905775 m m.lt_succ_self
    rw [w462446 m w915672, a1, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at a2
    rw [← w905775 k (Finset.mem_range.1 w456038), a1, show c' = 0 by simpa [Nat.cast_add_one_ne_zero] using a2]
    simp [coeff_X_pow, (Finset.mem_range.1 w456038).ne])) w632733 c' hn
  refine ⟨e' * e, fun s => (s ^ e') ^ r * z s, mul_ne_zero e1 e0, ((w847529 e').pow r).mul w617143,
    (((w578772 (w847529 _) (zero_pow e1)).eventually w747348).and w020316).mono fun s h => ?_⟩
  beta_reduce
  rw [pow_mul]
  generalize s ^ e' = t at h
  refine Eq.trans ?_ (mul_eq_zero_of_right ((t ^ r) ^ (m + 1)) h.2)
  conv_lhs => rw [eval₂_eq_sum_range, d3, Finset.sum_range_succ, add_comm, mul_pow,
    (d3 ▸ (w850106 ▸ w894543.map _ : w569026.Monic).coeff_natDegree : w569026.coeff (m + 1) = 1), map_one, one_mul]
  rw [w392929, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j, eval₂_add, eval₂_finsetSum, mul_add, Finset.mul_sum,
    eval₂_X_pow]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
  rw [h.1 j hj, eval₂_mul, eval₂_C, eval₂_X_pow, pow_mul, ← pow_sub_mul_pow (t ^ r) (Finset.mem_range.1 hj).le]
  ring

end w299695.C
