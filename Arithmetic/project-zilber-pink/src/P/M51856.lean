import P.M75138
import P.M27714

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w234091.w330145
open Matrix Complex Set Filter Topology MvPolynomial Metric w581521.v568754
open w581521.w964983 (v930430)
open v805736.w446365 (w844588)
variable {D : w063846} {Λ : Subgroup (w473129 D.n)}

theorem w025971 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [w615984 (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem w750584 {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem w013440 {y} (h : y ∈ D.X) : D.w496948 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
theorem w075266 (y) : D.v460018 ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.w889875
theorem w385314 {M k : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} (B : w776886 D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, w271445, p, a, -⟩ := B.w749805 y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), w615984 p, zero_pow w271445.ne', zero_mul])

theorem w789111 {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : w879198 ((· ∘ Sum.inl) '' S) n) : w879198 S n := w389093 p Sum.inl (by
  rintro (i | i)
  · exact w465756 _ i
  obtain ⟨P, m, h⟩ := h i
  refine w110703 _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem w826746 (w925231 : w006228) (w575353 : w946046) (it : w299484) (ir : D.w346320 D.X) {M k : ℕ} (m0 : 0 < M) (w894543 : 3 ∣ M) (f : w049370 D M Λ)
    (w450000 : 0 < k) {κ : Type} {b : κ → ℕ} {u : w295602 D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.w414667 ∧ w403676 D Λ (k * b i) fun y => u y i) : w879198 (v990159 b u D.X) (D.w457948 ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := w925231 D M m0 w894543
  obtain ⟨w, w579066, w338389⟩ := B.full
  have p := v113605 b (fun i => (h i).1.1) ir ⟨_, v929462 D⟩
  have w204465 := fun i => (w457948 D).pow_mem (h i).1 w
  have a := w575353 D M _ Θ 𝒯 m0 w894543 B ⊤ _ (w013440 (v929462 D))
  rw [w075266] at a
  generalize D.w457948 ⊤ D.y₀ + 1 = m at a ⊢
  replace a : w879198 (v990159 (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    w789111 (v113605 _ (Sum.rec (fun i => (B.w499379 i).1) fun i => (w204465 i).1) ir ⟨_, v929462 D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 w894543 B w (k * b i) Λ _ (w204465 i) ⟨w579066, w338389⟩ f (w540123 (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine w389093 p (fun i => i) (fun i => w465756 (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) w579066
    have := w750584 (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) w450000
    refine (w750584 _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((w750584 _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow w450000.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem v169393 (fl : w810138.w666576) (hc : Lie.w725101) (co : Lie.w264051) (w924829 : F.w311857) (w497427 : F.w973823) (fr : w640954) (ch : v568754.w832119) (ho : w444342)
    (w925231 : w006228) (w575353 : w946046) (it : w299484) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} (B : w776886 D M Λ k θ) {u}
    (w204465 : u ∈ D.w414667 ∧ w403676 D Λ (k * b) u) {h : MvPolynomial κ ℂ} (w271445 : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ w059429 Λ K)
    {A} (hA : A = v990159 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨w450000, m0, w894543, mm, w357546⟩ := B.w357546
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.w414667 ∧
      w403676 D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ w357546 i :) fun _ => w204465
  have ir : D.w346320 D.X := w075266 D.y₀ ▸ (w924829 D ⊤ _ (w013440 (v929462 D))).2.2.2.2.2.2.2.1
  have p := v113605 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, v929462 D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (w826746 w925231 w575353 it ir m0 w894543 mm w450000 hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, w456038, w475049, w303567⟩ := h2 ε ε0
    have w130284 := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono w456038
    obtain ⟨δ, δ0, hδ⟩ := w475049.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => w130284 (.inl i)).norm
      fun q v => norm_pos_iff.2 (w385314 B (w456038 v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod w475049).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((w130284 i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨w617143, w020316⟩, s, s0, q, v, t⟩
        replace w617143 : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := w617143
        rw [a1 t, w615984 h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at w617143
        obtain ⟨γ, g, q', v', rfl⟩ := w303567 q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left w617143 (by positivity)).le) (w385314 B v)
        simp only [fun i => (hU i).2 γ g q' (w456038 v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt w020316)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, w615984 h1, show (s, q).1 = 0 from z, zero_pow w271445.ne', zero_mul]), q, w456038 v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((w497427 D ⊤ _ (w013440 (v929462 D))).1 q ((w075266 _).ge v)).2]
  obtain ⟨r, Φ, w575353, w085608, f1, f2, w207706⟩ := w415586 hc co w924829 fr ch (fun i => (w357546 i).1.1) B.w729444 (fun _ => w385314 B) ⊤ q (w013440 v)
  generalize D.w457948 ⊤ q = m at Φ w085608 f1 f2 w207706 ⊢
  have r1 := lt_min w575353 (norm_pos_iff.2 s0)
  have w344057 : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn w344057)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (w344057 z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← w085608, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := w207706 s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem v887234 (fl : w810138.w666576) (hc : Lie.w725101) (co : Lie.w264051) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (fr : w640954) (ch : v568754.w832119)
    (ho : w444342) (w603763 : w812411) (w925231 : w006228) (w575353 : w946046) (it : w299484) : w150221 := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := w603763 D (D.w499190 M) fun _ u => w648609 lv (v905798 lv u)
  have w247127 := (w844588.1 w.1).1
  refine w844588.2 ⟨w247127, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, w731638⟩ := (w844588.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, w271445, h1, h2, h3⟩ := B.w749805 q hq
  have w450000 := B.w357546.1.ne'
  have a := v169393 fl hc co w924829 w497427 fr ch ho w925231 w575353 it B (u := g ^ k) ⟨(w457948 D).pow_mem (s g1) k, fun γ u =>
    w540123 l k γ (B.w357546.2.2.2.1.1 u)⟩ w271445 h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (w750584 _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => w025971 (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, w247127 u,
        Sum.rec (fun _ => by simp) fun _ => by simp [w731638 y u, w450000]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, w450000] using e (.inr ()))))

end w581521.w234091.w330145
