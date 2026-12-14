import P.M27608
import P.M18682
import P.M48563
import P.M75789
import P.M32178
import P.M92900
import P.M63070

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w056784.C.w008321
open Filter Topology w920401 MvPolynomial
open w299695 (w476770 w844193 w929030)
open w299695.C (w260169 elim w062348 w145791 w446852 w925138)

theorem w694252 {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (w523590 ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : w523590 ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (w523590 ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def w141995 (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem w261044 (wd : w260169) {y : (I → ℝ) → B → ℂ} (w223984 : Continuous y) (y2 : y.Injective) {G : w523590 (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ w510821.w233083 G (Finset.univ.map .inl) p) : w141995 ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have w780697 := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, w731638, w969539⟩ := w062348 wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) w780697) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => w969539 (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 w731638).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (w731638 (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem v655071 [DecidableEq I] [DecidableEq A] (wd : w260169) (al : w655437) (w055909 : w844193) (w364621 : w510821.w549130) {c S D δ : ℕ} (K : w263970 c)
    {L : List (w523590 I)} {y : (I → ℝ) → B → ℂ} (w223984 : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → w929030 I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, w476770 L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : w731930 (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, w141995 ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (w523590 (A ⊕ I))) (F' : ν → w929030 (A ⊕ I)), (∀ k, w476770 L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((w055909 _ L' _ 0 _ 0).2.2.1 ((w055909 _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(w055909 _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : w523590 (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have w857491 : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := w364621 c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := w694252 S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (w055909 _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, w857491, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [w857491] at d
    simpa using w261044 wd w223984 y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open w810138 w810138.w468798 w228282 Matrix
open w299695 (E Le)

theorem w768645 {g r : ℕ} (z : w541248 (g + r)) : AnalyticAt ℂ (fun z : w541248 (g + r) => w074208 (v918804 (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => w339855 analyticAt_id _ _

theorem w387751 {g r : ℕ} {T : w300491 (g + r)} (h : T.IsSymm) : w074208 (v918804 T) ∈ w624951 g ↔ T ∈ w982834 g r := by
  rw [w624951, Set.mem_setOf_eq, w809892 (A := v918804 T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem w360852 (coe : w264051) (w482889 : w144527) {g r : ℕ} (M : ℕ) {z : w541248 (g + r)} (h : sym z ∈ w982834 g r) (k : w247873 g r M) :
    AnalyticAt ℂ (fun z => w228282.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : w541248 (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ v481252 k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (w339855 analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := v481252 k.1 j))
  have a := fun a b => (w482889 g 1 a b (fun _ => 1) (w074208 (v918804 (sym z)), (2 * Real.pi * Complex.I : ℂ) • w476996 (sym z) *ᵥ v481252 k.1)
    one_pos ⟨1, fun u => by simp⟩ ((w387751 h.1).2 h)).1.comp_of_eq ((w768645 z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (w620206 z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem w203253 (w055909 : w844193) (w364621 : w510821.w549130) (w030712 : w710860) : w879594 := by
  classical
  intro good coe w482889 w480758 g M lv r R w785716 δ e ι w915273 β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, w915672, w905775, w383179, w550517, w548892, w421463⟩ := w480758 g r M _ R (good _ M lv.v639272)
    ((w299695.w848451 (by norm_num) M).trans w785716.1) w785716.2
  obtain ⟨F, f1, f2⟩ := w446852 (Set.range f)
  obtain ⟨F', w087246, w105579⟩ := w446852 (Set.range Q)
  have w595790 : w299695.w524132 (E 8 R) := (lv.w744622.mono ((w299695.w633640 95 M).trans w785716.1)).E 8
  have w069654 : E 8 R ≤ E 9 R := w299695.w848451 (by norm_num) R
  generalize E 8 R = b at c1 c2 w548892 w421463 w595790 w069654
  generalize E 9 R = b' at hc w069654
  obtain ⟨X, x1, w838305, w330657⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      w299695.w731930 (Fintype.card ι + 14 + 11) X = w299695.w731930 (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨w299695.w731930 15 _, w299695.w765902 _ _, (Le.mul Le.v952775 (Le.mul (j := 13) (Le.v570375 (by omega)) (Le.v570375 (by omega))))
      (w595790.mono (by omega)), w299695.w506559 _ _ _⟩
  have w419095 : ∀ t, sym (w074208 (τ t)) = τ t := fun t => w809892 (w383179 t).1.1
  choose k w303567 w824431 using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => w550517 p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, w731638, w969539, w120277, w393090, w002667⟩ := v655071 (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (w228282.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (v676901 (sym z.2))) n.1)
    w925138 w920401.A.w356135 w055909 w364621 K (y := fun t => w074208 (τ t)) (continuous_pi fun p => w915672.matrix_elem _ _)
    (fun t t' h => w905775 ((w419095 t).symm.trans ((congrArg sym h).trans (w419095 t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (w360852 coe w482889 M ((w419095 t).symm ▸ (w383179 t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, w339855 analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * w228282.co M (τ t) i) fun (i : v297605 (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [w421463 i, w548892 _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (w824431 n).totalDegree_le.trans (w303567 n)
      · obtain ⟨j, hj⟩ := w087246 n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, w419095]
      · exact (congrArg (· = 0) (w145791 (w824431 n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (w383179 t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) w595790) w838305 (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, w419095] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := w087246 n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← w299695.w284523, w330657]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [w731638, w419095, ht p hp]
  obtain ⟨T, d', w747348, w583709, w462446, w810668, w623347, w355749, w331617⟩ := w228282.w240050.w308778 (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ w982834 g r ∧ (∀ k, eval (w228282.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (v676901 T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, w339855 g2, s0, by rw [w969539, ht q hq], fun h => w120277 (h.mono fun s e =>
      (w401125 (e.trans s0.symm)).trans w731638), (w393090.and (((w768645 _).comp g2).continuousAt.eventually_mem
        ((w030712 g).1.mem_nhds ((w387751 (w620206 _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨w620206 _, (w387751 (w620206 _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => w105579 _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, w002667⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => w747348 i.1 i.2, fun t ht => (w331617 t ht).2.2.1⟩, w583709, w462446, w810668, w623347, w355749,
    fun t ht => (w331617 t ht).2.2.2⟩

end w056784.C.w008321
