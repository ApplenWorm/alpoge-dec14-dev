import P.M15935

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w399209 {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : w682469 K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := v109832.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem w029063 {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : w682469 K f) (n : ℕ) : w682469 K fun x => f x ^ n := by
  simpa using w682469.v227210 (Finset.range n) fun _ => h
theorem w781657 {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k w456038 w475049 using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => w056784.v542856.w626778 (w475049 i) (w456038 i) x
theorem w617535 {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (w085608 : f ≠ 0) (b : w720778 Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ w720778 Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← w182879, ← w182879, w145791 ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, w456038, w475049⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne w085608)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', w456038, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, w475049, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 w456038)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem w517224 {V : Set A} {δ R : ℕ} (h : w981314 Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, w418758 F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, w478944 (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', w066881, -, w258653⟩ := w056784.v542856.v901826 (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (w066881 F h).1, fun T t x ⟨s, s0, w410163⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (w258653 x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [w410163, w145791 y, s0]
end

theorem w290336 {M : ℕ} (hM : 0 < M) : w642562.w882505 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w642562.w882505, ← w961412, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def v512875 {α₀ α β : Type} {j M : ℕ} (c : w247873 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → w300491 (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × w247873 g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.v343061 (co M) c (p x.1) x.2)
theorem w553143 (w113447 : w697402) (w586492 : F.w579015) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (w595790 : w299695.w524132 R)
    (hM : 0 < M) (w841755 : w521616 g r M (w102747 g M)) (eq : w703694 g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (w247873 g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : w247873 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → w300491 (g + r)}
    (hp : ∀ i, p i ∈ w982834 g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, w418758 f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ w982834 g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, w341306 R f → f (v512875 c a₀ a b p) = 0 → f (v512875 c a₀ a' b' p') = 0) ∧
      ∀ f, w682469 K f → f (v512875 c a₀ a' b' p') = 0 → f (v512875 c a₀ a b p) = 0 := by
  refine (w024099 w113447 w586492 w595790 c1 (β := Option (β ⊕ Fin j × w247873 g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (w642562.w882505 M) (Sum.elim b fun x => F.v343061 (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have w588463 : 1 ≤ R := le_trans (by norm_num) w595790
  have w617143 : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (w341306.v121055 (((w493005.v910903 (Sum.inr none)).pow _).mono c0)
    (w493005.v122109.mono (Nat.zero_le _)) w588463) (sub_eq_zero.2 (w290336 hM))
  have w020316 : w642562.w882505 M - b' none = 0 := h3 _ ((w682469.v910903 (Sum.inr none)).v121055 (w682469.const (w374978 K (w556295.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 w617143]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 w042049 using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (w341306.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × w247873 g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact w493005.v910903 _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 w020316] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, w780697⟩, w991243⟩ := w841755.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (w682469.v910903 (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 w780697 x hx)⟩,
      fun o => (w991243 o).imp fun x => nz _⟩)
  have s1 : v512875 c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (w042049 i.1) i.2]
  have s2 : v512875 c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (w642562.w882505 M)
      (Sum.elim b fun x : Fin j × w247873 g r M => F.v343061 (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.w876644 (Sum.map id some)), h3 _ (w303101 hf (Sum.map id some))]
end w228282.w018871
