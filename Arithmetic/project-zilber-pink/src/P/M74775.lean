import P.M58596
import P.M94744
import P.M49144
import P.M53587

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w801962
open Matrix Complex MvPolynomial Filter Topology
open w810138 (w478944)
open w581521.v783488 (w122178)
section
variable {A ι n : Type} [Fintype n] [DecidableEq n] {X : Set A}

def w929671 (X : Set A) (F : ι → A → ℂ) (P : MvPolynomial ι ℂ) : Prop := ∀ x ∈ X, ∀ s : ℂ, eval (fun o => s * F o x) P = 0

theorem v164489 {F : ι → A → ℂ} {y : A} (hy : y ∈ X) (h : ∀ P, w929671 X F P → ∀ i, w929671 X F (pderiv i P)) {P : MvPolynomial ι ℂ}
    (v : w929671 X F P) : P = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  change P.coeff d = 0
  induction d using WellFoundedLT.induction generalizing P with
  | ind d ih =>
  rcases eq_or_ne d 0 with rfl | d0
  · have := v y hy 0
    simp only [zero_mul, eval_zero'] at this
    exact this
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 d0
  obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single i 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
  have := ih e (lt_of_le_of_ne le_self_add fun z => by simpa using DFunLike.congr_fun z i) (h P v i)
  rw [coeff_pderiv] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem w047497 {𝓜 : Subalgebra ℂ (A → ℂ)} {F : ι → A → ℂ} (h : ∀ i, F i ∈ 𝓜) (P : MvPolynomial ι ℂ) :
    (fun x => eval (fun o => F o x) P) ∈ 𝓜 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact 𝓜.algebraMap_mem a
  | add p q a b => simp only [map_add]; exact add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact mul_mem a (h i)

theorem w201548 (σ : ℂ ≃+* ℂ) (z : ι → ℂ) (P : MvPolynomial ι ℂ) :
    σ (eval z P) = eval (fun o => σ (z o)) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]

theorem w151649 {R S : n → n → ℂ} {a : n → Option n → ℂ} (h : ∀ i, ∑ o, a i o • o.elim (R i) S = 0) :
    (∏ i, a i none) * (of R).det = (of fun i j => -a i (some j)).det * (of S).det := by
  rw [← det_diagonal, ← det_mul, ← det_mul]
  refine congrArg det (Matrix.ext fun i k => ?_)
  have := congrFun (h i) k
  rw [Fintype.sum_option] at this
  rw [diagonal_mul]
  simp only [Matrix.mul_apply, of_apply, neg_mul, Finset.sum_neg_distrib]
  simpa [eq_neg_iff_add_eq_zero] using this

theorem v537254 {𝓜 : Subalgebra ℂ (A → ℂ)}
    (ir : ∀ f ∈ 𝓜, ∀ f' ∈ 𝓜, (∀ x ∈ X, f x * f' x = 0) → (∀ x ∈ X, f x = 0) ∨ ∀ x ∈ X, f' x = 0)
    (w636601 : (A → ℂ) → A → n → ℂ) (ch : ∀ (F : Option n → A → ℂ) P, (∀ o, F o ∈ 𝓜) → w929671 X F P → ∀ x ∈ X, ∀ s,
      ∑ o, eval (fun o => s * F o x) (pderiv o P) • w636601 (F o) x = 0)
    (σ : ℂ ≃+* ℂ) (R : A → A → Prop) (r1 : ∀ x ∈ X, ∃ x' ∈ X, R x x') (r2 : ∀ x' ∈ X, ∃ x ∈ X, R x x')
    {F F' : ι → A → ℂ} (m : ∀ i, F i ∈ 𝓜 ∧ F' i ∈ 𝓜) (p : ∀ x x', R x x' → w478944 (fun i => σ (F i x)) fun i => F' i x')
    (rel : ∀ e : Option n → ι, ∃ P ≠ 0, w929671 X (F ∘ e) P) (W : (n → A → ℂ) → A → ℂ)
    (hW : ∀ f x, W f x = (of fun i => w636601 (f i) x).det) (I J : n → ι) (w359042 : W (F ∘ J) ∈ 𝓜) {y : A} (hy : y ∈ X)
    (h0 : W (F ∘ J) y ≠ 0) : ∃ b ∈ 𝓜, (∃ x' ∈ X, b x' ≠ 0) ∧ ∀ x ∈ X, ∀ x' ∈ X, R x x' →
      b x' * (σ (W (F ∘ I) x) * W (F' ∘ J) x' - σ (W (F ∘ J) x) * W (F' ∘ I) x') = 0 := by
  let e : n → Option n → ι := fun i o => o.elim (I i) J
  have tr : ∀ x x', R x x' → ∃ t : ℂ, t ≠ 0 ∧ ∀ s i Q, eval (fun o => s * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) Q) =
      σ (eval (fun o => σ.symm (s * t) * (F ∘ e i) o x) Q) := fun x x' h => by
    obtain ⟨t, t0, ht⟩ := p x x' h
    refine ⟨t, t0, fun s i Q => ?_⟩
    rw [w201548]
    refine congrArg (eval · _) (funext fun o => ?_)
    rw [map_mul, σ.apply_symm_apply, mul_assoc]
    exact congrArg (s * ·) (congrFun ht (e i o))
  have w942729 : ∀ s i o, (fun x => s * (F ∘ e i) o x) ∈ 𝓜 ∧ (fun x => s * (F' ∘ e i) o x) ∈ 𝓜 := fun s i o =>
    ⟨𝓜.smul_mem (m _).1 s, 𝓜.smul_mem (m _).2 s⟩
  have ex : ∀ i, ∃ P, w929671 X (F ∘ e i) P ∧ ∃ s, ∃ x' ∈ X,
      eval (fun o => s * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) (pderiv none P)) ≠ 0 := fun i => by
    by_contra H
    obtain ⟨P, P0, v⟩ := rel (e i)
    have z : ∀ P, w929671 X (F ∘ e i) P → w929671 X (F ∘ e i) (pderiv none P) := fun P v x hx s => by
      obtain ⟨x', hx', r⟩ := r1 x hx
      obtain ⟨t, t0, ht⟩ := tr x x' r
      by_contra q
      refine H ⟨P, v, σ s / t, x', hx', ?_⟩
      rwa [ht, div_mul_cancel₀ _ t0, σ.symm_apply_apply, map_ne_zero]
    refine P0 (v164489 hy (fun P v o => ?_) v)
    rcases o with _ | j
    · exact z P v
    refine fun x hx s => (ir _ (w047497 (fun o => (w942729 s i o).1) _) _ w359042 fun x hx => ?_).resolve_right (fun q => h0 (q y hy)) x hx
    have := ch (F ∘ e i) P (fun o => (m _).1) v x hx s
    rw [Fintype.sum_option, z P v x hx s, zero_smul, zero_add] at this
    rw [hW, mul_eq_zero, or_iff_not_imp_right]
    exact fun q => congrFun (eq_zero_of_vecMul_eq_zero q (v := fun j => eval (fun o => s * (F ∘ e i) o x) (pderiv (some j) P))
      ((vecMul_eq_sum _ _).trans this)) j
  choose P v s ne using ex
  have v' : ∀ i, w929671 X (F' ∘ e i) (map (σ : ℂ →+* ℂ) (P i)) := fun i x' hx' s => by
    obtain ⟨x, hx, r⟩ := r2 x' hx'
    obtain ⟨t, -, ht⟩ := tr x x' r
    rw [ht, v i x hx, map_zero]
  let b : n → A → ℂ := fun i x' => eval (fun o => s i * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) (pderiv none (P i)))
  have w841755 : ∀ i, b i ∈ 𝓜 := fun i => w047497 (fun o => (w942729 _ i o).2) _
  refine ⟨∏ i, b i, prod_mem fun i _ => w841755 i, (Finset.prod_induction b (fun f => f ∈ 𝓜 ∧ ∃ x ∈ X, f x ≠ 0)
    (fun f g ⟨a, x, hx, a'⟩ ⟨c, z, hz, c'⟩ => ⟨mul_mem a c, by_contra fun q => (ir f a g c fun w hw => by_contra fun k =>
      q ⟨w, hw, k⟩).elim (fun k => a' (k x hx)) fun k => c' (k z hz)⟩) ⟨one_mem _, y, hy, one_ne_zero⟩
        fun i _ => ⟨w841755 i, ne i⟩).2, fun x hx x' hx' r => ?_⟩
  obtain ⟨t, -, ht⟩ := tr x x' r
  let a : n → Option n → ℂ := fun i o => eval (fun o => σ.symm (s i * t) * (F ∘ e i) o x) (pderiv o (P i))
  have d1 := w151649 (R := fun i => w636601 ((F ∘ I) i) x) (S := fun i => w636601 ((F ∘ J) i) x) (a := a) fun i =>
    (Finset.sum_congr rfl fun o _ => by cases o <;> rfl).trans (ch (F ∘ e i) _ (fun o => (m _).1) (v i) x hx _)
  have d2 := w151649 (R := fun i => w636601 ((F' ∘ I) i) x') (S := fun i => w636601 ((F' ∘ J) i) x') (a := fun i o => σ (a i o)) fun i =>
    (Finset.sum_congr rfl fun o _ => by rw [pderiv_map, ht]; cases o <;> rfl).trans 
      (ch (F' ∘ e i) _ (fun o => (m _).2) (v' i) x' hx' (s i))
  have d3 := congrArg σ d1
  have w485701 : σ (of fun i j => -a i (some j)).det = (of fun i j => -σ (a i (some j))).det :=
    ((σ : ℂ →+* ℂ).map_det _).trans (congrArg det (Matrix.ext fun i j => map_neg σ _))
  rw [map_mul, map_mul, map_prod, w485701, ← hW, ← hW] at d3
  rw [← hW, ← hW] at d2
  rw [Finset.prod_apply, Finset.prod_congr rfl fun i _ => show b i x' = σ (a i none) from ht _ _ _]
  linear_combination W (F' ∘ J) x' * d3 - σ (W (F ∘ J) x) * d2
end

variable {D : w063846}
def w636601 (c : w122178 D) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f y) fun p => fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1)

theorem v113546 (c : w122178 D) {ι : Type} [Fintype ι] {F : ι → w295602 D.n ℝ → ℂ} {P : MvPolynomial ι ℂ}
    (a : ∀ o, AnalyticOnNhd ℂ (fun v => F o (c.pt v)) c.Ω) (v : w929671 D.X F P) {x : w295602 D.n ℝ} (hx : x ∈ D.X) (s : ℂ) :
    ∑ o, eval (fun o => s * F o x) (pderiv o P) • w636601 c (F o) x = 0 := by
  obtain ⟨m1, w066881, -⟩ := c.bij.2 x hx
  funext q
  rw [Finset.sum_apply]
  refine Fin.cases ?_ (fun q => ?_) q
  · have := ((w810138.v818778.w018071 P _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 fun o => hasDerivAt_mul_const (x := s) (F o x))).unique
        ((hasDerivAt_const s 0).congr_of_eventuallyEq (.of_forall (v x hx)))
    exact (w810138.v818778.w538036 _ _ _).symm.trans this
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun s => ∑ o, eval (fun o => s * F o x) (pderiv o P) *
    fderiv ℂ (fun v => F o (c.pt v)) (c.cd x) (Pi.single q 1)) (g := fun _ => 0) (continuous_finset_sum _ fun o _ =>
      ((MvPolynomial.continuous_eval _).comp (by fun_prop)).mul continuous_const) continuous_const fun s s0 => ?_) s
  have := ((w810138.v818778.w018071 P _).hasFDerivAt.comp (c.cd x)
    (hasFDerivAt_pi.2 fun o => (a o _ m1).differentiableAt.hasFDerivAt.const_mul s)).unique
      ((hasFDerivAt_const 0 _).congr_of_eventuallyEq ((c.op.1.eventually_mem m1).mono fun w h => v _ (c.bij.1 w h).1 s))
  have := (w810138.v818778.w538036 _ _ _).symm.trans (DFunLike.congr_fun this (Pi.single q 1))
  rw [w066881] at this
  refine mul_left_cancel₀ (show s ≠ 0 from s0) ?_
  rw [Finset.mul_sum, mul_zero]
  exact (Finset.sum_congr rfl fun o _ => mul_left_comm _ _ _).trans this

theorem rel (sl : w964983.w388141) (h : F.w982208) {M w m : ℕ} (m0 : 0 < M) (w894543 : 3 ∣ M) (hm : D.w457948 ⊤ D.y₀ = m)
    {G : Option (Fin (m + 1)) → w295602 D.n ℝ → ℂ} (g : ∀ o, D.w387038 M w (G o)) : ∃ P ≠ 0, w929671 D.X G P := by
  obtain ⟨C, hC⟩ := h D M ⊤ D.y₀ m0 w894543 w964983.v715206.w831843
  obtain ⟨𝓜, w989108⟩ := (sl D).1
  rw [hm] at hC
  obtain ⟨d, hd⟩ : ∃ d, d = C * (w * (m + 1) + 1) ^ m := ⟨_, rfl⟩
  let t : (Fin (m + 1) → Fin (d + 1)) → Option (Fin (m + 1)) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((m + 1) * d - ∑ i, (α i : ℕ)) fun i => α i
  have w109547 : Function.Injective t := fun α β h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) (some i))
  have w684822 : ∀ α, ∑ o, t α o = (m + 1) * d := fun α => (Fintype.sum_option _).trans (Nat.sub_add_cancel
    ((Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.lt_succ_iff.1 (α i).2).trans (by simp)))
  have w857491 : ∀ α (s : ℂ) x, ∏ o, (s * G o x) ^ t α o = s ^ ((m + 1) * d) * ∏ o, G o x ^ t α o := fun α s x => by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w684822]
  have dep : ¬LinearIndependent ℂ fun α (x : D.v460018 ⊤ D.y₀) => (∏ o, G o ^ t α o) x := fun li => by
    have := hC (w * ((m + 1) * d)) _ (fun α => ∏ o, G o ^ t α o) (fun α => ⟨(w989108 _).1 (prod_mem fun o _ =>
      _root_.pow_mem ((w989108 _).2 (g o).1) _), fun γ a y b => by
        simp only [Finset.prod_apply, Pi.pow_apply, (g _).2 γ a y b, w857491, pow_mul]⟩) li
    have a : w * ((m + 1) * d) + 1 ≤ (w * (m + 1) + 1) * (d + 1) := by nlinarith [Nat.zero_le (w * (m + 1))]
    have c := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a m))
    rw [mul_pow, ← mul_assoc, ← hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at c
    exact absurd (Nat.le_of_mul_le_mul_right c (by positivity)) (by omega)
  obtain ⟨c, hc, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨∑ α, monomial (t α) (c α), fun z => h0 ?_, fun x hx s => ?_⟩
  · have := congrArg (fun P => P.coeff (t α₀)) z
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, w109547.eq_iff] using this
  · have := congrFun hc ⟨x, hx, w964983.v715206.w889875.ge trivial⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.prod_apply, Pi.pow_apply] at this
    rw [map_sum, ← mul_zero (s ^ ((m + 1) * d)), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), w857491, mul_left_comm]

theorem w732350 (ch : N.w722121) (w924829 : F.w311857) (sl : w964983.w388141) (w845117 : F.w982208) (w097175 : v783488.v824674) (wo : v783488.w580855) (m0 : v132643) : w563233 := by
  intro D C c σ y y' u M w ι F F' M0 w654583 h w357546 p
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ h
  suffices key : ∀ I J : Fin (c.N + 1) → ι, v778588 c (F ∘ J) y ≠ 0 →
      σ (v778588 c (F ∘ I) y) * v778588 c (F' ∘ J) y' = σ (v778588 c (F ∘ J) y) * v778588 c (F' ∘ I) y' from fun I J => by
    by_cases a : v778588 c (F ∘ J) y = 0
    · by_cases b : v778588 c (F ∘ I) y = 0
      · rw [a, b, map_zero, zero_mul, zero_mul]
      · exact (key J I b).symm
    · exact key I J a
  intro I J h0
  obtain ⟨𝓜, w989108⟩ := (sl D).1
  obtain ⟨-, -, -, -, w464246⟩ := w097175 D c
  have ir := (w924829 D ⊤ _ w964983.v715206.w831843).2.2.2.2.2.2.2.1
  rw [show D.v460018 ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (w964983.v715206.w889875.ge trivial)] at ir
  replace ir := fun f a f' b => ir f f' ((w989108 f).1 a).1 ((w989108 f').1 b).1
  obtain ⟨A, -, hA⟩ := C.lin M σ y y' u M0 w654583 h
  obtain ⟨⟨u', -, h', e⟩, -⟩ := m0 D (w964141 C) σ y y' u h
  have r2 : ∀ x' ∈ D.X, ∃ x ∈ D.X, C.w202300 σ u M x x' := fun x' hx' =>
    let ⟨x, v, a, b⟩ := (w964141 C).tot M _ _ _ _ M0 w654583 h' x' hx'
    ⟨x, (C.wf _ _ _ _ a).2.1, (e M M0 x x').2 ⟨v, a, b⟩⟩
  have w247127 : ∀ I, D.w387038 M ((c.N + 1) * w + 1) (v778588 c (F ∘ I)) := fun I => wo D c M w _ fun i => (w357546 _).1
  have w187560 : ∀ I, v778588 c (F' ∘ I) ∈ 𝓜 := fun I => (w989108 _).2 (wo D c M w _ fun i => (w357546 _).2).1
  obtain ⟨b, w841755, ⟨x₀, hx₀, w277002⟩, hb⟩ := v537254 ir (w636601 c) (fun G P g v x hx s => v113546 c (fun o => (w464246 _).1 ((w989108 _).1 (g o)).1) v hx s)
    σ (C.w202300 σ u M) (fun x hx => let ⟨x', v, a, b⟩ := (hA x hx).1; ⟨x', (C.wf _ _ _ _ a).2.1, v, a, b⟩) r2
    (fun i => ⟨(w989108 _).2 (w357546 i).1.1, (w989108 _).2 (w357546 i).2.1⟩) p
    (fun e => rel sl w845117 M0 w654583 (w964983.v715206.w392110 ch w924829 c) fun o => (w357546 _).1) (v778588 c) (fun _ _ => rfl) I J ((w989108 _).2 (w247127 J).1) hy h0
  obtain ⟨k, w450000, w338389⟩ := (C.base M M0 w654583).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  choose Q w087246 w105579 using fun I => (w338389 ((c.N + 1) * w + 1) _).1
    (add_one_mul k ((c.N + 1) * w + 1) ▸ w964983.v715206.w186267 sl (w964983.v715206.w638585 sl (w247127 J) k) (w247127 I))
  let E : (Fin (c.N + 1) → ι) → w295602 D.n ℝ → ℂ := fun I x' => eval (fun i => (A *ᵥ C.θ M x') i) (map (σ : ℂ →+* ℂ) (Q I))
  have w597002 : ∀ I, E I ∈ 𝓜 := fun I => w047497 (fun i => by
    have := sum_mem (S := 𝓜) (t := Finset.univ) fun j _ => 𝓜.smul_mem ((w989108 _).2 ((C.base M M0 w654583).1.w499379 j)) (A i j)
    rwa [Finset.sum_fn] at this) _
  have w735378 : ∀ x ∈ D.X, ∀ x', C.w202300 σ u M x x' → ∃ t : ℂ, (v778588 c (F ∘ J) x ≠ 0 → t ≠ 0) ∧ ∀ I, E I x' = t * σ (v778588 c (F ∘ I) x) :=
    fun x hx x' ⟨v, a, b⟩ => by
      obtain ⟨t, t0, ht⟩ := (hA x hx).2 x' v a b
      refine ⟨t ^ ((c.N + 1) * w + 1) * σ (v778588 c (F ∘ J) x ^ k), fun z => mul_ne_zero (pow_ne_zero _ t0)
        ((map_ne_zero σ).2 (pow_ne_zero _ z)), fun I => ?_⟩
      rw [mul_assoc, ← map_mul, show v778588 c (F ∘ J) x ^ k * v778588 c (F ∘ I) x = _ from w105579 I x hx, w201548,
        ← w406886.w145791 ((w087246 I).map _), ← ht]
  have z := (ir b w841755 _ (sub_mem (mul_mem (w597002 I) (w187560 J)) (mul_mem (w597002 J) (w187560 I))) fun x' hx' => by
    obtain ⟨x, hx, r⟩ := r2 x' hx'
    obtain ⟨t, -, ht⟩ := w735378 x hx x' r
    simp only [Pi.sub_apply, Pi.mul_apply, ht]
    linear_combination t * hb x hx x' hx' r).resolve_left (fun z => w277002 (z x₀ hx₀)) y' hy'
  obtain ⟨t, t0, ht⟩ := w735378 y hy y' ⟨u, h, fun i j => by simp⟩
  simp only [Pi.sub_apply, Pi.mul_apply, ht] at z
  exact mul_left_cancel₀ (t0 h0) (by linear_combination z)

end w581521.w234091.w801962
