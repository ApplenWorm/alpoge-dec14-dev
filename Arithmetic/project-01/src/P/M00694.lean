import P.M62711
import P.M61426
import P.M61471
set_option autoImplicit false

open MvPolynomial Matrix
open Fintype (card)
namespace w249175.P.w843713
variable {ι T α : Type} {d e : ℕ} {f f' : (ι → Q) → Q}
def w954675 (e : ℕ) (f : (ι → Q) → Q) : Prop := ∃ P : MvPolynomial ι Q, P.IsHomogeneous e ∧ ∀ z, eval z P = f z

theorem w954675.co (i : ι) : w954675 1 fun z => z i := ⟨X i, isHomogeneous_X _ _, fun _ => eval_X _⟩

theorem w954675.mul (h : w954675 d f) (h' : w954675 e f') : w954675 (d + e) fun z => f z * f' z :=
  let ⟨P, a, b⟩ := h; let ⟨P', a', b'⟩ := h'; ⟨P * P', a.mul a', fun z => by rw [map_mul, b, b']⟩

theorem w954675.v121055 (h : w954675 e f) (h' : w954675 e f') : w954675 e fun z => f z - f' z :=
  let ⟨P, a, b⟩ := h; let ⟨P', a', b'⟩ := h'; ⟨P - P', a.sub a', fun z => by rw [map_sub, b, b']⟩

theorem w954675.v454453 {u : (ι → Q) → α → Q} (h : ∀ a, w954675 1 (u · a)) (w : Fin e → α) : w954675 e fun z => v454453 e (u z) w := by
  choose P a b using h
  exact ⟨∏ s, P (w s), by simpa using IsHomogeneous.prod Finset.univ (fun s => P (w s)) (fun _ => 1) fun s _ => a _, fun z => by simp [w249175.v454453, b]⟩

theorem w954675.v580090 [Fintype α] (p : α → Q) {u : (ι → Q) → α → Q} (h : ∀ a, w954675 e (u · a)) : w954675 e fun z => p ⬝ᵥ u z := by
  choose P a b using h
  exact ⟨∑ i, C (p i) * P i, IsHomogeneous.sum _ _ _ fun i _ => (a i).C_mul _, fun z => by simp [dotProduct, b]⟩

variable [Fintype ι]
theorem w954675.v957874 (g : (ι → Q) ≃ₗ[Q] ι → Q) {u : (ι → Q) → ι → Q} (h : ∀ a, w954675 e (u · a)) (i : ι) : w954675 e fun z => g (u z) i := by
  classical
  have q : ∀ y, g y i = LinearMap.toMatrix' g.toLinearMap i ⬝ᵥ y := fun y => (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap y) i).symm
  simp only [q]
  exact w954675.v580090 _ h

theorem w954675.v489398 (h : w954675 e f) : ∃ p : w387038 e ι, ∀ z, f z = p ⬝ᵥ w249175.v454453 e z :=
  let ⟨_, a, b⟩ := h; (w249175.P.w039315.v489398 a).imp fun _ q z => (b z).symm.trans (q z)

omit [Fintype ι] in
theorem v388347 (e : ℕ) (c : Q) (z : ι → Q) : v454453 e (c • z) = c ^ e • v454453 e z := by
  funext w
  simp only [v454453, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]

theorem v081207 {P : MvPolynomial ι Q} (h : P.IsHomogeneous e) (c : Q) (z : ι → Q) : eval (c • z) P = c ^ e * eval z P := by
  obtain ⟨p, q⟩ := w954675.v489398 ⟨P, h, fun _ => rfl⟩
  rw [q, q, v388347, dotProduct_smul, smul_eq_mul]

theorem v804236 (P : MvPolynomial ι Q) (t : ℕ) (z : ι → Q) (v : Q) (h : ∀ s : Q, eval (s • z) P = s ^ t * v) : eval z (homogeneousComponent t P) = v := by
  have q : ∑ n ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial n (eval z (homogeneousComponent n P)) = Polynomial.monomial t v := Polynomial.funext fun s => by
    rw [Polynomial.eval_monomial, mul_comm, ← h, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.eval_monomial, v081207 (homogeneousComponent_isHomogeneous n P), mul_comm]
  have r := congrArg (Polynomial.coeff · t) q
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, if_true] at r
  split_ifs at r with l
  · exact r
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero, r]

theorem const {x : T → ι → Q} (ne : ∀ a, x a ≠ 0) (w403806 : ∀ P P', w929671 x (P * P') → w929671 x P ∨ w929671 x P') {A B : ι → MvPolynomial ι Q} (hA : ∀ i, (A i).IsHomogeneous e)
    (hB : ∀ i, (B i).IsHomogeneous e) (l : T → Q) (hl : ∀ a i, eval (x a) (A i) = l a * eval (x a) (B i)) {S : Set (MvPolynomial ι Q)} (hS : ∀ P ∈ S, w929671 x P) {t : ℕ}
    (ht : ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span (Set.range B ∪ S)) {a₀ : T} {i₀ : ι} (n0 : eval (x a₀) (B i₀) ≠ 0) :
    ∃ c : Q, ∀ a (s : Q) i, eval (s • x a) (A i) = c * eval (s • x a) (B i) := by
  classical
  have hl' : ∀ a (s : Q) i, eval (s • x a) (A i) = l a * eval (s • x a) (B i) := fun a s i => by rw [v081207 (hA i), v081207 (hB i), hl, mul_left_comm]
  have st : ∀ P ∈ Ideal.span (Set.range B ∪ S), ∃ P', ∀ a (s : Q), eval (s • x a) P' = l a * eval (s • x a) P := fun P h => by
    induction h using Submodule.span_induction with
    | mem P h =>
      rcases h with ⟨i, rfl⟩ | h
      · exact ⟨A i, fun a s => hl' a s i⟩
      · exact ⟨0, fun a s => by rw [hS P h, map_zero, mul_zero]⟩
    | zero => exact ⟨0, fun a s => by rw [map_zero, mul_zero]⟩
    | add P P' _ _ h h' => exact h.elim fun U u => h'.elim fun U' u' => ⟨U + U', fun a s => by rw [map_add, map_add, u, u', mul_add]⟩
    | smul c P _ h => exact h.elim fun U u => ⟨c * U, fun a s => by rw [smul_eq_mul, map_mul, map_mul, u, mul_left_comm]⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule Q (T → Q), V = .span Q (Set.range fun w a => v454453 t (x a) w) := ⟨_, rfl⟩
  have : FiniteDimensional Q V := hV ▸ FiniteDimensional.span_of_finite Q (Set.finite_range _)
  have mp : ∀ v ∈ V, LinearMap.mulLeft Q l v ∈ V := hV.le.trans ((Submodule.span_le (p := V.comap (LinearMap.mulLeft Q l))).2 (Set.range_subset_iff.2 fun w => by
    obtain ⟨P, p1, p2⟩ := w954675.v454453 (u := fun z => z) w954675.co w
    obtain ⟨U, u⟩ := st P (ht P p1)
    obtain ⟨p, q⟩ := w954675.v489398 ⟨_, homogeneousComponent_isHomogeneous t U, fun _ => rfl⟩
    refine hV.ge ((Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun a => ?_⟩)
    rw [Finset.sum_apply]
    exact (q (x a)).symm.trans (v804236 U t _ _ fun s => by rw [u, v081207 p1, p2, mul_left_comm]; rfl)))
  have fin : (Set.range l).Finite := (Module.End.finite_hasEigenvalue ((LinearMap.mulLeft Q l).restrict mp).dualMap).subset (by
    rintro _ ⟨a, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (LinearMap.proj a).comp V.subtype) ⟨Module.End.mem_eigenspace_iff.2 (LinearMap.ext fun v => rfl), fun z => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne a)
    exact Finset.prod_ne_zero_iff.2 (fun (_ : Fin t) (_ : _ ∈ Finset.univ) => hi) (LinearMap.congr_fun z ⟨_, hV.ge (Submodule.subset_span ⟨fun _ => i, rfl⟩)⟩))
  have pr : ∀ s : Finset Q, w929671 x (∏ c ∈ s, (A i₀ - C c * B i₀)) → ∃ c, w929671 x (A i₀ - C c * B i₀) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun h => absurd (h a₀ 1) (by simp)
    | insert c s n ih =>
      rw [Finset.prod_insert n]
      exact fun h => (w403806 _ _ h).elim (⟨c, ·⟩) ih
  obtain ⟨c, hc⟩ := pr fin.toFinset fun a s => by
    rw [map_prod]
    exact Finset.prod_eq_zero (fin.mem_toFinset.2 ⟨a, rfl⟩) (by rw [map_sub, map_mul, eval_C, hl', sub_self])
  refine ⟨c, fun a s i => ?_⟩
  have q := (w403806 (B i₀) (A i - C c * B i) fun a s => by
    have u := hc a s
    rw [map_sub, map_mul, eval_C, hl'] at u
    rw [map_mul, map_sub, map_mul, eval_C, hl']
    linear_combination eval (s • x a) (B i) * u).resolve_left (fun h => n0 (by simpa using h a₀ 1)) a s
  rwa [map_sub, map_mul, eval_C, sub_eq_zero] at q

theorem v537254 (w420966 : w573538) (hk : w678707) (lin : w013658) (w626225 : w392073)
    (w581994 : ∀ (κ μ : Type) [Fintype κ] [Fintype μ] (G : Matrix κ μ Q) (B : ℝ), (∀ i, ht (v122109 (G i)) ≤ B) → ht (v122109 fun p : κ × μ => G p.1 p.2) ≤ card κ * B)
    {D : Type} [AddCommGroup T] [AddCommGroup D] {k : w036667} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (m : w794653 k R β x ξ τ) (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : w036667)
    (Y : Set T) (H : ℝ) (hY : ∀ b (p : w387038 (2 * R) ι), (∀ a ∈ Y, p ⬝ᵥ v454453 (2 * R) (x a) = 0) → p ⬝ᵥ v454453 (2 * R) (x b) = 0)
    (h : ∀ a ∈ Y, ∀ n ∈ ({1, 2} : Set ℕ), w878349 k₁ (g (x (n • a))) ∧ ht (g (x (n • a))) ≤ H) : w773707 β ξ (w731930 2 R * (H + 1)) ∧
      ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, w231743 k₁ (F i)) ∧ ∀ a, w478944 (F *ᵥ v454453 4 (g (x a))) (g (x (2 • a))) := by
  classical
  obtain ⟨L, ex⟩ := m.tor.exact
  obtain ⟨ne, ad⟩ := m.ext L ex
  obtain ⟨le, -, N2⟩ := m.le
  have w902116 : ∀ a, g (x a) ≠ 0 := fun a => g.map_ne_zero_iff.2 (ne a)
  have den : ∀ e ≤ 2 * R, ∀ f, w954675 e f → (∀ a ∈ Y, f (x a) = 0) → ∀ b, f (x b) = 0 := fun e l f hf z b => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne b)
    have q := hf.mul (w954675.v454453 (u := fun z => z) w954675.co fun _ : Fin (2 * R - e) => i)
    rw [Nat.add_sub_cancel' l] at q
    obtain ⟨p, q⟩ := q.v489398
    exact (mul_eq_zero.1 ((q _).trans (hY b p fun a ha => (q _).symm.trans (mul_eq_zero_of_left (z a ha) _)))).resolve_right
      (Finset.prod_ne_zero_iff.2 fun (_ : Fin (2 * R - e)) (_ : _ ∈ Finset.univ) => hi)
  have H0 : 0 ≤ H := by
    by_contra n
    exact one_ne_zero (den 0 (Nat.zero_le _) (fun _ => 1) ⟨1, isHomogeneous_one _ _, fun _ => map_one _⟩ (fun a ha => (n ((hk _ Unit _ 1).1.trans (h a ha 1 (by simp)).2)).elim) 0)
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (ne 0)
  have w296434 : ξ 0 o ≠ 0 := by
    obtain ⟨c, c0, u⟩ := m.par 0
    rw [u, map_zero]
    exact mul_ne_zero c0 ho
  obtain ⟨F₀, f1, f2⟩ : ∃ F₀ : Matrix ι (Fin 4 → ι) Q, (∀ a, F₀ *ᵥ v454453 4 (g (ξ a)) = ξ 0 o • g (ξ (2 • a))) ∧ ∀ a, w478944 (F₀ *ᵥ v454453 4 (g (x a))) (g (x (2 • a))) := by
    have q := w954675.v454453 (e := 2) (w954675.v957874 g.symm w954675.co)
    choose F₀ q using fun i => (w954675.v957874 g (u := fun z j => v008408 L (g.symm z) (g.symm z) (j, o)) (fun j => w954675.v580090 (L (j, o)) fun w => (q w.1).mul (q w.2)) i).v489398
    have r : ∀ z, (of F₀) *ᵥ v454453 4 (g z) = g fun j => v008408 L z z (j, o) := fun z => funext fun i => (q i (g z)).symm.trans (by rw [g.symm_apply_apply])
    refine ⟨of F₀, fun a => ?_, fun a => ?_⟩
    · rw [r, ex, ← map_smul, two_nsmul, sub_self]
      exact congrArg g (funext fun j => mul_comm _ _)
    · obtain ⟨c, c0, u⟩ := ad a a
      refine ⟨c * x 0 o, mul_ne_zero c0 ho, ?_⟩
      rw [r, u, ← map_smul, two_nsmul, sub_self]
      exact congrArg g (funext fun j => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))
  choose y w223984 c1 c0 y2 using fun (a : Y) (n : ({1, 2} : Set ℕ)) => (h a a.2 n n.2).1
  have yh : ∀ a n, ht (y a n) ≤ H := fun a n => ((hk _ Unit _ 1).2.1 _ ⟨_, c0 a n, y2 a n⟩).ge.trans (h a a.2 n n.2).2
  have w253539 : ∀ a n, y a n ≠ 0 := fun a n z => w902116 _ (by rw [y2 a n, z, smul_zero])
  have fx : ∀ (s : Q ≃ₐ[k₁] Q) a n i, s (y a n i) = y a n i := fun s a n i => s.commutes ⟨_, w223984 a n i⟩
  obtain ⟨u, hu⟩ : ∃ u : ({1, 2} : Set ℕ), u.1 = 1 := ⟨⟨1, by simp⟩, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v : ({1, 2} : Set ℕ), v.1 = 2 := ⟨⟨2, by simp⟩, rfl⟩
  have w619415 : ∀ a : Y, g (x a) = c1 a u • y a u := fun a => by rw [← y2, hu, one_nsmul]
  have w491099 : ∀ a : Y, g (x (2 • a)) = c1 a v • y a v := fun a => by rw [← y2, w573381]
  obtain ⟨Γ, g1, g2, w731638⟩ := lin (Y × ι × ι) (ι × (Fin 4 → ι)) k₁ (fun p => w401430 (Pi.single p.2.1 (y p.1 v p.2.2) - Pi.single p.2.2 (y p.1 v p.2.1)) (v454453 4 (y p.1 u))) fun s p =>
    ⟨p, 1, one_ne_zero, funext fun w => by simp [w401430, v454453, fx, Pi.single_apply, apply_ite s]⟩
  have wd : ∀ (p : ι × (Fin 4 → ι) → Q) (a : Y) i j, p ⬝ᵥ w401430 (Pi.single i (y a v j) - Pi.single j (y a v i)) (v454453 4 (y a u)) = 0 ↔
      ((of fun i w => p (i, w)) *ᵥ v454453 4 (g (x a))) i * (F₀ *ᵥ v454453 4 (g (x a))) j - ((of fun i w => p (i, w)) *ᵥ v454453 4 (g (x a))) j * (F₀ *ᵥ v454453 4 (g (x a))) i = 0 := fun p a i j => by
    obtain ⟨c, n, q⟩ := f2 a
    have e : ∀ z : ι → Q, p ⬝ᵥ w401430 z (v454453 4 (y a u)) = z ⬝ᵥ (of fun i w => p (i, w)) *ᵥ v454453 4 (y a u) := fun z => by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, w401430, Finset.mul_sum, of_apply, mul_left_comm (z _)]
    rw [q, w491099, w619415, v388347, mulVec_smul, e, sub_dotProduct, single_dotProduct, single_dotProduct, ← mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero n (c0 a v)) (pow_ne_zero 4 (c0 a u)))]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Eq.congr_left (by ring)
  have n0 : ∀ a, F₀ *ᵥ v454453 4 (g (x a)) ≠ 0 := fun a => (f2 a).elim fun c q => q.2 ▸ smul_ne_zero q.1 (w902116 _)
  obtain ⟨j, hj⟩ : ∃ j, (of fun i w => Γ j (i, w)) *ᵥ v454453 4 (g (x 0)) ≠ 0 := by
    by_contra! n
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 fun p => F₀ p.1 p.2).1 fun p => (wd _ p.1 p.2.1 p.2.2).2 (sub_eq_zero.2 (mul_comm _ _)))
    have e' : F₀ = ∑ j, c j • of fun i w => Γ j (i, w) := Matrix.ext fun i w => by simpa [Matrix.sum_apply] using (congrFun e (i, w)).symm
    exact n0 0 (by rw [e', sum_mulVec]; exact Finset.sum_eq_zero fun j _ => by rw [smul_mulVec, n, smul_zero])
  have h1 := w731638 (5 * H) (by positivity) (fun p => (((hk _ _ (w401430 (y p.1 v) (v454453 4 (y p.1 u))) _).2.2.2.2.2.1 fun w => by
      by_cases a : w.1 = p.2.1 <;> by_cases b : w.1 = p.2.2
      · exact .inl (by simp [w401430, ← a, ← b])
      · exact .inr ⟨(p.2.2, w.2), 1, IsOfFinOrder.one, by simp [w401430, ← a, b]⟩
      · exact .inr ⟨(p.2.1, w.2), -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by simp [w401430, ← b, a]⟩
      · exact .inl (by simp [w401430, a, b])).trans_eq ((hk _ _ _ _).2.2.2.1 (w253539 _ _) (by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (w253539 p.1 u)
        exact Function.ne_iff.2 ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => hi⟩))).trans (by
      rw [(hk _ Unit _ 1).2.2.2.2.1]
      push_cast
      linarith [yh p.1 u, yh p.1 v])) j
  have w674330 : ∀ i, w231743 k₁ ((of fun i w => Γ j (i, w)) i) := fun i w => g1 j (i, w)
  have w247127 := fun a i i' => (wd (Γ j) a i i').1 ((g2 _).2 (Submodule.subset_span ⟨j, rfl⟩) (a, i, i'))
  have w860464 : ht (v122109 fun p : ι × (Fin 4 → ι) => (of fun i w => Γ j (i, w)) p.1 p.2) ≤ _ := h1
  generalize (of fun i w => Γ j (i, w)) = F at hj w674330 w247127 w860464
  have hm : ∀ e (p : w387038 e ι), w954675 e fun z => p ⬝ᵥ v454453 e (g z) := fun e p => w954675.v580090 p (w954675.v454453 (w954675.v957874 g w954675.co))
  have w187560 := fun i i' => den 8 (by omega) _ (((hm 4 (F i)).mul (hm 4 (F₀ i'))).v121055 ((hm 4 (F i')).mul (hm 4 (F₀ i)))) fun a ha => w247127 ⟨a, ha⟩ i i'
  choose A a1 a2 using fun i => hm 4 (F i)
  choose B w747348 w583709 using fun i => hm 4 (F₀ i)
  choose i₀ hi using fun a => Function.ne_iff.1 (n0 a)
  have hi' : ∀ a, F₀ (i₀ a) ⬝ᵥ v454453 4 (g (x a)) ≠ 0 := hi
  obtain ⟨t, -, ht'⟩ := w626225 ι R (Set.range B ∪ {P | P.IsHomogeneous β ∧ w929671 x P}) (by omega) (by
      rintro _ (⟨i, rfl⟩ | q)
      exacts [⟨4, by omega, w747348 i⟩, ⟨β, by omega, q.1⟩]) fun z q => by
    by_contra n
    obtain ⟨a, c, n', rfl⟩ := m.cut z n fun p r => by
      obtain ⟨P, p1, p2⟩ := w954675.v580090 p (w954675.v454453 (u := fun z => z) w954675.co)
      exact (p2 z).symm.trans (q P (.inr ⟨p1, fun a s => by rw [v081207 p1, (p2 _).trans (r a), mul_zero]⟩))
    exact mul_ne_zero (pow_ne_zero 4 n') (hi' a) ((congrArg (c ^ 4 * ·) (w583709 (i₀ a) (x a))).symm.trans ((v081207 (w747348 _) c (x a)).symm.trans (q _ (.inl ⟨_, rfl⟩))))
  obtain ⟨c, hc⟩ := const ne m.w455305.w403806 a1 w747348 (fun a => F (i₀ a) ⬝ᵥ v454453 4 (g (x a)) / F₀ (i₀ a) ⬝ᵥ v454453 4 (g (x a))) (fun a i => by
    rw [a2, w583709, div_mul_eq_mul_div, eq_div_iff (hi' a)]
    exact sub_eq_zero.1 (w187560 i (i₀ a) a)) (fun P q => q.2) ht' (a₀ := 0) (i₀ := i₀ 0) (by rw [w583709]; exact hi' 0)
  have hc' : ∀ a (s : Q), F *ᵥ v454453 4 (g (s • x a)) = c • F₀ *ᵥ v454453 4 (g (s • x a)) := fun a s => funext fun i => (a2 i _).symm.trans ((hc a s i).trans (by rw [w583709]; rfl))
  have hc1 : ∀ a, F *ᵥ v454453 4 (g (x a)) = c • F₀ *ᵥ v454453 4 (g (x a)) := fun a => by simpa using hc' a 1
  have w684624 : c ≠ 0 := fun z => hj (by rw [hc1, z, zero_smul])
  refine ⟨?_, F, w674330, fun a => (f2 a).elim fun s q => ⟨c * s, mul_ne_zero w684624 q.1, by rw [hc1, q.2, smul_smul]⟩⟩
  obtain ⟨G, -, w475049, w303567⟩ := lin Y _ k₁ (fun a => v454453 β (y a u)) fun s a => ⟨a, 1, one_ne_zero, funext fun w => by simp [v454453, fx]⟩
  have w991681 : ∀ i a, G i ⬝ᵥ v454453 β (g (x a)) = 0 := fun i => den β (by omega) _ (hm β (G i)) fun a ha => by
    rw [w619415 ⟨a, ha⟩, v388347, dotProduct_smul, (w475049 _).2 (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c * ξ 0 o)⁻¹ three_pos
  have s0 : s ≠ 0 := fun z => inv_ne_zero (mul_ne_zero w684624 w296434) (by rw [← hs, z, zero_pow three_ne_zero])
  let E := (Fintype.equivFin (Fin β → ι)).symm
  refine ⟨g.trans (LinearEquiv.smulOfNeZero Q _ s s0), _, F, of fun i => G (E i), ?_, fun z q q' => by_contra fun n => ?_, fun a => ?_⟩
  · have h2 := w581994 _ _ (of fun i => G (E i)) _ fun i => w303567 (β * H) (by positivity) (fun a => ((hk _ Unit _ 1).2.2.2.2.1 β).trans_le (mul_le_mul_of_nonneg_left (yh a u) β.cast_nonneg)) (E i)
    have h3 := (Nat.cast_le (α := ℝ)).2 (((v974137.v952775 (N := card ι) (β := β) (Nat.le_add_left _ R) (by omega)).trans (w420966.2.2.1 0 R _ (w420966.2.1 0 R))).trans (w420966.1 _ 2 R R (by omega) le_rfl))
    rw [Fintype.card_fin] at h2
    refine (hk _ _ _ _).2.2.2.2.2.2.1.trans ((add_le_add (w860464.trans ?_) (h2.trans_eq ?_)).trans ((v974137.v957874 H0).trans (mul_le_mul_of_nonneg_right h3 (by positivity))))
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have w570428 : (2 : ℝ) ≤ card ι := by exact_mod_cast N2
      push_cast
      generalize (card ι : ℝ) = N at w570428
      have w182631 : 0 ≤ N ^ 4 := by positivity
      generalize N ^ 4 = M at w182631
      rw [mul_assoc, mul_assoc, mul_left_comm N (M + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)) (by positivity)
    · rw [Fintype.card_fun, Fintype.card_fin]
  · obtain ⟨a, r, w575353, e⟩ := m.cut (g.symm z) (g.symm.map_ne_zero_iff.2 n) fun p r => by
      obtain ⟨p', e⟩ := (w954675.v580090 p (w954675.v454453 (w954675.v957874 g.symm w954675.co))).v489398
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((w475049 p').1 fun a => by
        have : p' ⬝ᵥ v454453 β (g (x a)) = 0 := (e (g (x a))).symm.trans (by rw [g.symm_apply_apply]; exact r a)
        rwa [w619415 a, v388347, dotProduct_smul, smul_eq_zero_iff_right (pow_ne_zero _ (c0 a u))] at this)
      rw [e z, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      rw [← E.apply_symm_apply i]
      exact congrFun q (E.symm i)
    rw [g.symm_apply_eq.1 e, map_smul, v388347, mulVec_smul, hc1] at q'
    exact smul_ne_zero (pow_ne_zero 4 w575353) (smul_ne_zero w684624 (n0 a)) q'
  · obtain ⟨r, -, e⟩ := m.par a
    show _ *ᵥ v454453 β (s • g (ξ a)) = 0 ∧ F *ᵥ v454453 4 (s • g (ξ a)) = s • g (ξ (2 • a))
    refine ⟨funext fun i => ?_, ?_⟩
    · show G (E i) ⬝ᵥ _ = 0
      rw [e, map_smul, v388347, v388347, dotProduct_smul, dotProduct_smul, w991681, smul_zero, smul_zero]
    · have q := hc' (τ a) r
      rw [← e, f1] at q
      rw [v388347, mulVec_smul, q, smul_smul c, smul_smul, pow_succ', hs, inv_mul_cancel_right₀ (mul_ne_zero w684624 w296434)]

end w249175.P.w843713
