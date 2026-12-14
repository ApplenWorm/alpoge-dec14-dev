import P.M33457
import P.M75789

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.Z.w089604
open Filter Topology Polynomial w299695.C Asymptotics
variable {E F K Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Field K] [Fintype Y]

theorem w965629 (wd : w260169) {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
    (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    ∃ (q : (Option Y → ℂ) → ℂ) (W : (w964983 (Y → ℂ))[X]), AnalyticAt ℂ q 0 ∧ W.Monic ∧ W.map (w353206 0) = X ^ μ ∧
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
  refine ⟨q, X ^ μ - W, h1, monic_X_pow_sub h2, by simp [w120277], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have w002667 : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := w393090
  simp [a0, e] at w002667
def w966260 (φ : w964983 E →+* K) (h : w964983 E) : Prop := ∃ (α : Type) (U : Ultrafilter α) (x : α → E), Tendsto x U (𝓝 0) ∧
  (∀ f, φ f = 0 → w656176 U x f = 0) ∧ w656176 U x h ≠ 0
def Loc (φ : w964983 E →+* K) : Prop := ∀ f, (∀ᶠ x in 𝓝 0, w353206 x f = 0) → φ f = 0
variable (E K) in
def w645653 : Prop := ∀ (φ : w964983 E →+* K) h, Loc φ → φ h ≠ 0 → w966260 φ h
theorem Loc.comp {φ : w964983 F →+* K} (l : Loc φ) {B : F → E} (w747348 : AnalyticAt ℂ B 0) (w277002 : B 0 = 0) : Loc (φ.comp (v024928 w747348 w277002)) :=
  fun _ h => l _ ((w578772 w747348 w277002).eventually h)
theorem pull {A : E → F} {B : F → E} (a1 : AnalyticAt ℂ A 0) (a0 : A 0 = 0) (w747348 : AnalyticAt ℂ B 0) (w277002 : B 0 = 0)
    (e : ∀ y, A (B y) = y) {φ : w964983 F →+* K} (l : Loc φ) {h : w964983 F}
    (H : ∀ ψ : w964983 E →+* K, Loc ψ → (∀ f, ψ (v024928 a1 a0 f) = φ f) → w966260 ψ (v024928 a1 a0 h)) : w966260 φ h := by
  have k : ∀ f, φ.comp (v024928 w747348 w277002) (v024928 a1 a0 f) = φ f := fun f => congrArg φ (Subtype.ext (funext fun y => congrArg f.1 (e y)))
  obtain ⟨α, U, x, a, b, c⟩ := H _ (l.comp w747348 w277002) k
  exact ⟨α, U, A ∘ x, (w578772 a1 a0).comp a, fun f z => b (v024928 a1 a0 f) ((k f).trans z), c⟩
theorem triv {φ : w964983 E →+* K} (l : Loc φ) {h : w964983 E} (hh : φ h ≠ 0) (H : ∀ f, φ f = 0 → ∀ᶠ x in 𝓝 0, w353206 x f = 0) : w966260 φ h := by
  have := frequently_iff_neBot.1 (not_eventually.1 (mt (l h) hh))
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | ¬ w353206 x h = 0})
  exact ⟨E, U, id, hU.trans inf_le_left, fun f z => w859688.2 ((H f z).filter_mono (hU.trans inf_le_left)),
    w859688.not.2 (Ultrafilter.eventually_not.1 (le_principal_iff.1 (hU.trans inf_le_right)))⟩
theorem v675756 (wd : w260169) (ih : w645653 (Y → ℂ) K) {φ : w964983 (Option Y → ℂ) →+* K} (l : Loc φ) {h P} (hh : φ h ≠ 0) (p1 : φ P = 0)
    (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) : w966260 φ h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W w087246 _ w105579 using fun f : w964983 (Option Y → ℂ) => w069549 wd P.2 hμ.symm f.2
  obtain ⟨q0, w492572, w579066, w247127, w187560, w850106⟩ := w965629 wd P.2 hμ.symm
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have w553975 : AnalyticAt ℂ (fun (w : Option Y → ℂ) y => w (some y)) 0 := analyticAt_pi_iff.2 fun y => c (some y)
  have a0 : ∀ (f q : w964983 (Option Y → ℂ)) (W : (w964983 (Y → ℂ))[X]), (∀ᶠ w in 𝓝 0, w353206 w f = w353206 w q * w353206 w P +
      W.eval₂ (w353206 fun y => w (some y)) (w none)) → W.eval₂ (φ.comp (v024928 w553975 rfl)) (φ ⟨_, c none⟩) = φ f := fun f q W e => by
    have := l (q * P + W.eval₂ (v024928 w553975 rfl) ⟨_, c none⟩ - f) (e.mono fun w e => by
      rw [map_sub, map_add, map_mul, e, hom_eval₂]; exact sub_self _)
    rwa [map_sub, map_add, map_mul, p1, mul_zero, zero_add, hom_eval₂, sub_eq_zero] at this
  have a1 := fun f => a0 f ⟨_, w087246 f⟩ _ (w105579 f)
  have a2 := (a0 0 (-⟨_, w579066⟩) w492572 (w850106.mono fun w e => by rw [e.2, map_neg, neg_mul]; exact (neg_add_cancel _).symm)).trans φ.map_zero
  obtain ⟨Q, t, a3, w560602, w531508⟩ := v784864 _ ⟨w492572, w247127, a2⟩ ((a1 h).trans_ne hh)
  obtain ⟨α, U, x, hx, w731638, w969539⟩ := ih _ _ (l.comp w553975 rfl) w560602
  obtain ⟨θ, hθ⟩ := ((Ultrafilter.eventually_not.2 (w859688.not.1 w969539)).mono fun s c => IsAlgClosed.exists_root (Q.map (w353206 (x s))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  obtain ⟨c1, c2⟩ := w531508 _ (w656176 U x) w731638 w969539 (Germ.coeRingHom _ θ) (w468355.2 hθ)
  have w392929 := w468355.1 (c1 w492572 a2)
  have w462446 : ∀ᶠ y in 𝓝 0, ∀ j ∈ Finset.range μ, ‖w353206 y (w492572.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (w481393 _ analyticAt_id rfl).continuousAt.norm.eventually_le_const (by
      show ‖w353206 0 (w492572.coeff j)‖ < 1
      rw [← coeff_map, w187560]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨z, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map θ) (le_principal_iff.2
    ((w392929.and (hx.eventually w462446)).mono fun s c => by
      have m := w247127.map (w353206 (x s))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, w247127.natDegree_map, ← w247127.natDegree_map (w353206 0), w187560,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have w810668 : w492572.eval₂ (w353206 0) z = 0 := tendsto_nhds_unique_of_eventuallyEq ((w354640 w492572 (a := ((0 : Y → ℂ), z)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hx hc)) tendsto_const_nhds w392929
  rw [← eval_map, w187560, eval_pow, eval_X] at w810668
  obtain rfl := eq_zero_of_pow_eq_zero w810668
  have w383179 : Tendsto (fun a (o : Option Y) => o.elim (θ a) (x a)) U (𝓝 0) := tendsto_pi_nhds.2 fun o => by
    cases o
    exacts [hc, tendsto_pi_nhds.1 hx _]
  have w550517 : ∀ f, ∀ᶠ a in U, w353206 (fun o : Option Y => o.elim (θ a) (x a)) f = (W f).eval₂ (w353206 (x a)) (θ a) := fun f => by
    filter_upwards [w383179.eventually (w850106.and (w105579 f)), w392929] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨α, U, _, w383179, fun f z => w859688.2 (((w550517 f).and (w468355.1 (c1 _ ((a1 f).trans z)))).mono fun s d => d.1.trans d.2),
    fun d => c2 (w468355.2 (((w550517 h).and (w859688.1 d)).mono fun s d => d.1.symm.trans d.2))⟩
theorem w131407 (wd : w260169) (κ : Type) [Fintype κ] : w645653 (κ → ℂ) K := by
  refine Fintype.induction_empty_option (P := fun κ _ => w645653 (κ → ℂ) K) (fun A B _ e ih φ h l hh => ?_)
    (fun φ h l hh => triv l hh fun f z => .of_forall fun x => by_contra fun n => ?_) (fun Y _ ih φ h l hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    exact pull (A := fun (w : A → ℂ) b => w (e.symm b)) (B := fun w a => w (e a))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id (e a)) rfl (fun y => by simp) l
      fun ψ a b => ih ψ _ a ((b h).trans_ne hh)
  · have : f * ⟨fun _ => (w353206 x f)⁻¹, analyticAt_const⟩ = 1 := Subtype.ext (funext fun y => by
      rw [Subsingleton.elim y x]; exact mul_inv_cancel₀ n)
    simpa [z] using congrArg φ this
  by_cases H : ∀ f, φ f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · exact triv l hh fun f z => v532100 f.2 (H f z)
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have k := fun a : ℂ => (c none).mul (analyticAt_const (v := a))
  refine pull (w563956 (k (v none)) (analyticAt_pi_iff.2 fun y => (c (some y)).add (k (v (some y))))) ?_
    (w563956 (k (v none)⁻¹) (analyticAt_pi_iff.2 fun y => (c (some y)).sub (k ((v none)⁻¹ * v (some y))))) ?_ (fun y => ?_) l
    fun ψ a b => v675756 wd ih a ((b h).trans_ne hh) ((b P).trans p1) fun d => p2 (d.mono fun u e => Eq.trans (congrArg P.1 ?_) e)
  all_goals ext o; cases o <;> simp [v0, mul_assoc]

theorem w723884 : w884326 := fun κ ι _ _ f h p hf hh z => by
  have t : AnalyticAt ℂ (fun x => p + x) 0 := analyticAt_const.add analyticAt_id
  let J : Ideal (w964983 (κ → ℂ)) := ⟨⟨⟨{g | g.1 =O[𝓝 0] fun x => ∑ i, ‖f i (p + x)‖}, IsBigO.add⟩, isBigO_zero _ _⟩, fun c g m =>
    ((c.2.continuousAt.tendsto.isBigO_one ℝ).mul m).congr_right fun _ => one_mul _⟩
  obtain ⟨N, hN⟩ : (⟨_, hh.comp_of_eq t (add_zero p)⟩ : w964983 (κ → ℂ)) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨a, b⟩
    by_contra n
    have k : ∀ g, (algebraMap _ (FractionRing (_ ⧸ P))).comp (Ideal.Quotient.mk P) g = 0 ↔ g ∈ P := fun g =>
      (IsFractionRing.to_map_eq_zero_iff (R := w964983 (κ → ℂ) ⧸ P)).trans Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨α, U, x, c, d, e⟩ := w131407 w925138 κ _ _ (fun g y => (k g).2 (a (EventuallyEq.trans_isBigO y (isBigO_zero _ _))))
      ((k _).not.2 n)
    refine e (w859688.2 (((Tendsto.comp (t.continuousAt.tendsto.trans_eq (congrArg 𝓝 (add_zero p))) c).eventually z).mp
      ((eventually_all.2 fun i => w859688.1 (d ⟨_, (hf i).comp_of_eq t (add_zero p)⟩ ((k _).2 (a (isBigO_of_le _ fun y => ?_))))).mono
        fun _ u v => v u)))
    exact (Finset.single_le_sum (f := fun i => ‖f i (p + y)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)
  obtain ⟨C, hC⟩ := IsBigO.bound hN
  refine ⟨N, C, ?_⟩
  rw [← map_add_left_nhds_zero, eventually_map]
  exact hC.mono fun x e => (norm_pow _ _).ge.trans (e.trans_eq (by rw [Real.norm_of_nonneg (by positivity)]))

end w581521.Z.w089604
