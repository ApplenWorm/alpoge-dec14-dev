import Mathlib

set_option autoImplicit false
namespace w399838.w561525.w523430
open Matrix MvPolynomial
variable {κ σ ι Y : Type} {n : ℕ}
theorem v015178 (ρ : κ → Fin n → ℂ) (h : ∀ ξ, (∀ i, ρ i ⬝ᵥ ξ = 0) → ξ = 0) : ∃ I : Fin n → κ, (of fun j => ρ (I j)).det ≠ 0 := by
  obtain ⟨τ, a, -, s, l⟩ := exists_linearIndependent' ℂ ρ
  have t : ⊤ ≤ Submodule.span ℂ (Set.range (ρ ∘ a)) := s ▸ top_le_iff.2 (by_contra fun z => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 z)
    have e : ∀ v, φ v = v ⬝ᵥ fun i => φ (Pi.single i 1) := fun v => LinearMap.pi_apply_eq_sum_univ φ v |>.trans
      (Finset.sum_congr rfl fun i _ => congrArg (v i * φ ·) (funext fun j => by simp [Pi.single_apply, eq_comm]))
    exact p (LinearMap.ext fun v => by
      rw [e, h _ fun i => (e _).symm.trans (q (Submodule.subset_span ⟨i, rfl⟩)), dotProduct_zero]; rfl))
  have e := (Pi.basisFun ℂ (Fin n)).indexEquiv (Module.Basis.mk l t)
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp e e.injective))).ne_zero⟩
theorem w151649 {b : Fin n → ℂ} {a ρ ρ' : Fin n → Fin n → ℂ} (h : ∀ i, b i • ρ' i + ∑ l, a i l • ρ l = 0) :
    (∏ i, (0 - b i)) * (of ρ').det = (of a).det * (of ρ).det := by
  rw [← det_mul_column, ← det_mul]
  exact congrArg det (Matrix.ext fun i j => (show _ = (-(b i • ρ' i)) j by simp).trans
    ((congrFun (neg_eq_of_add_eq_zero_right (h i)) j).trans (Finset.sum_apply _ _ _)))
theorem w079626 {a : Fin n → ℂ} {ρ : Fin n → Fin n → ℂ} (h : ∑ l, a l • ρ l = 0) (i) : a i * (of ρ).det = 0 :=
  mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => congrFun (eq_zero_of_vecMul_eq_zero z (funext fun j =>
    (Finset.sum_apply _ _ _).symm.trans (congrFun h j))) i)
theorem w625244 [Fintype κ] (u : κ → ℂ) {a : ℕ} (p : 0 < a) : ‖u‖ ^ a ≤ ‖fun i => u i ^ a‖ := by
  have k := fun x (h : 0 ≤ x) => Real.le_rpow_inv_iff_of_pos h (norm_nonneg fun i => u i ^ a) (Nat.cast_pos.2 p)
  simp only [Real.rpow_natCast] at k
  exact (k _ (norm_nonneg _)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (k _ (norm_nonneg _)).2
    ((norm_pow _ _).ge.trans (norm_le_pi_norm (fun i => u i ^ a) i)))
theorem w244202 [Fintype σ] {P : MvPolynomial σ ℂ} {d : ℕ} (h : P.IsHomogeneous d) {x} (e : eval x P = 0)
    (z : 0 < d → ∀ o, pderiv o P = 0) : P = 0 := by
  rcases d with _ | d
  · rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)] at e ⊢
    rw [show P.coeff 0 = 0 from (eval_C _).symm.trans e, C_0]
  · simpa [z d.succ_pos, Nat.cast_add_one_ne_zero] using h.sum_X_mul_pderiv.symm
theorem v655071 {e Δ w : ℕ} (u : Y → Option (Fin (e + 1)) → ℂ) (h : ∀ j m (P : Fin m → MvPolynomial _ ℂ), (∀ i, (P i).IsHomogeneous j) →
    LinearIndependent ℂ (fun i y => eval (u y) (P i)) → m ≤ Δ * (w * j + 1) ^ e) : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧
      P.IsHomogeneous ((e + 1) * (Δ * (w * (e + 1) + 1) ^ e + 1)) ∧ ∀ y, eval (u y) P = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = Δ * (w * (e + 1) + 1) ^ e + 1 := ⟨_, rfl⟩
  rw [← hN]
  let m : (Fin (e + 1) → Fin N) → Option (Fin (e + 1)) →₀ ℕ := fun a =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((e + 1) * N - ∑ i, (a i).1) fun i => a i
  have hm : ∀ a, (monomial (m a) (1 : ℂ)).IsHomogeneous ((e + 1) * N) := fun a => isHomogeneous_monomial _ (by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel ((Finset.sum_le_card_nsmul _ _ N fun i _ => (a i).2.le).trans_eq (by simp)))
  obtain ⟨g, g1, a, g2⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent ℂ fun a y => eval (u y) (monomial (m a) 1) => by
    have := h _ _ _ (fun i => hm _) (l.comp _ (Fintype.equivFin _).symm.injective)
    have p : 0 < N := by omega
    have q := Nat.mul_le_mul_left Δ (Nat.pow_le_pow_left (show w * ((e + 1) * N) + 1 ≤ (w * (e + 1) + 1) * N by nlinarith) e)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at this
    rw [mul_pow, ← mul_assoc Δ] at q
    exact absurd (Nat.le_of_mul_le_mul_right (this.trans q) (Nat.pow_pos p)) (by omega)
  refine ⟨∑ a, g a • monomial (m a) 1, fun z => g2 (Fintype.linearIndependent_iff.1 ((basisMonomials _ ℂ).linearIndependent.comp m
    fun a b e => funext fun i => Fin.ext (DFunLike.congr_fun e (some i))) g z a), .sum _ _ _ fun a _ =>
      (homogeneousSubmodule _ ℂ _).smul_mem _ (hm a), fun y => ?_⟩
  simpa only [map_sum, smul_eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun g1 y
theorem v751435 (u : Y → σ → ℂ) (P : MvPolynomial σ ℂ) (y : Y) : aeval (fun i y => u y i) P y = eval (u y) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem w825111 {j i : ℕ} (u : Y → σ → ℂ) (v : Y → κ → ℂ) (h : ∀ I : Fin j → σ, (fun y => ∏ l, u y (I l)) ∈
    Submodule.span ℂ (Set.range fun k y => v y k)) {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous (j * i)) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous i ∧ ∀ y, eval (u y) P = eval (v y) Q := by
  have : (homogeneousSubmodule σ ℂ (j * i)).map (aeval fun i y => u y i).toLinearMap ≤
      (homogeneousSubmodule κ ℂ i).map (aeval fun i y => v y i).toLinearMap := by
    rw [← homogeneousSubmodule_one_pow, ← homogeneousSubmodule_one_pow _ i, pow_mul, Submodule.map_pow (n := i),
      Submodule.map_pow (n := i)]
    refine pow_le_pow_left' ?_ i
    rw [homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow, Submodule.map_span, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, z, rfl⟩
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 z
    choose I hI using fun l => (f l).2
    refine Submodule.span_mono (s := Set.range fun k y => v y k) (by rintro _ ⟨k, rfl⟩; exact ⟨X k, ⟨k, rfl⟩, aeval_X _ k⟩) ?_
    convert h I using 1
    simp [List.prod_ofFn, ← hI, Finset.prod_fn]
  obtain ⟨Q, q, e⟩ := this ⟨P, p, rfl⟩
  exact ⟨Q, q, fun y => (v751435 u P y).symm.trans ((congrFun e y).symm.trans (v751435 v Q y))⟩
theorem v072991 [Fintype ι] [Fintype κ] {V : Type} [AddCommGroup V] [Module ℂ V] (g : ι ⊕ κ → V) : ∃ m ≤ Fintype.card ι + Fintype.card κ,
    ∃ e : Fin m → ι ⊕ κ, LinearIndependent ℂ (g ∘ e) ∧ (∀ a, g a ∈ Submodule.span ℂ (Set.range (g ∘ e))) ∧
      ∀ a, g (.inl a) ∈ Submodule.span ℂ (g ∘ e '' {i | ∃ b, e i = .inl b}) := by
  classical
  obtain ⟨s, s1, -, s2, w624511⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ g) (Set.empty_subset (Set.range .inl))
  obtain ⟨t, -, t1, t2, w823203⟩ := exists_linearIndepOn_extension w624511 s.subset_univ
  have e := (Fintype.equivFin t).symm
  have k : ∀ a ∈ t, ∃ i, (e i).1 = a := fun a m => ⟨e.symm ⟨a, m⟩, by simp⟩
  refine ⟨_, (set_fintype_card_le_univ t).trans_eq Fintype.card_sum, fun i => e i, w823203.comp e e.injective, fun a =>
    Submodule.span_mono ?_ (t2 ⟨a, trivial, rfl⟩), fun a => Submodule.span_mono ?_ (s2 ⟨_, ⟨a, rfl⟩, rfl⟩)⟩ <;> rintro _ ⟨b, m, rfl⟩
  · exact (k b m).imp fun _ => congrArg g
  · exact (k b (t1 m)).imp fun _ z => ⟨(s1 m).imp fun _ w => z.trans w.symm, congrArg g z⟩
theorem w122263 (J : Matrix (Fin n) (Fin n) ℂ) (x : Fin (n + 1) → ℂ) (l : Fin (n + 1) → Fin n → ℂ) :
    (of fun j => (Fin.cons (x j) fun a => ∑ k, J a k * l j k : Fin (n + 1) → ℂ)).det =
      J.det * (of fun j => (Fin.cons (x j) (l j) : Fin (n + 1) → ℂ)).det := by
  have : (of (vecCons (vecCons 1 0) fun k => vecCons 0 fun a => J a k)).det = J.det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ, ← det_transpose J]
    simp [submatrix, transpose]
  rw [← this, mul_comm, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [mul_apply, Fin.sum_univ_succ]) fun a => by
    simp [mul_apply, Fin.sum_univ_succ, mul_comm])
theorem w990506 {j : ℕ} (I : Fin j → σ) : (∏ l, X (I l) : MvPolynomial σ ℂ).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) 1 fun l _ => isHomogeneous_X ℂ (I l)
theorem w728920 {s : Set (Y → ℂ)} {f : Y → ℂ} {y : Y} (h : f ∈ Submodule.span ℂ s) (z : ∀ g ∈ s, g y = 0) : f y = 0 :=
  (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) y))).2 z h
theorem w521833 {x : Fin n → ℂ} (h : x ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ ‖t • x‖ = 1 :=
  ⟨(‖x‖ : ℂ)⁻¹, by simpa using h, by simp [norm_smul, h]⟩
theorem w479638 {V : Type} [AddCommGroup V] [Module ℂ V] {g : κ → V} {t : ℂ} (h : t ≠ 0) :
    (LinearIndependent ℂ g → LinearIndependent ℂ fun i => t • g i) ∧
      Submodule.span ℂ (Set.range g) ≤ Submodule.span ℂ (Set.range fun i => t • g i) :=
  ⟨fun l => l.units_smul fun _ => Units.mk0 t h, Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    (Submodule.smul_mem_iff _ h).1 (Submodule.subset_span ⟨i, rfl⟩))⟩
theorem v956908 [Fintype ι] (j : ℕ) (u : Y → Fin n → ℂ) (Q : ι → MvPolynomial (Fin n) ℂ) (y₀ : Y) (h : ∀ y, ∃ i, eval (u y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card ι + n ^ j, ∃ (e : Fin m → ι ⊕ (Fin j → Fin n)) (t : ℂ), t ≠ 0 ∧ ∀ θ : Y → Fin m → ℂ,
      (∀ y i, θ y i = t * eval (u y) ((e i).elim Q fun I => ∏ l, X (I l))) → LinearIndependent ℂ (fun i y => θ y i) ∧ ‖θ y₀‖ = 1 ∧
        (∀ y, ∃ i, (∃ b, e i = .inl b) ∧ θ y i ≠ 0) ∧ ∀ i (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous (j * i) →
          ∃ P' : MvPolynomial (Fin m) ℂ, P'.IsHomogeneous i ∧ ∀ y, eval (u y) P = eval (θ y) P' := by
  obtain ⟨g, hg⟩ : ∃ g : ι ⊕ (Fin j → Fin n) → Y → ℂ, ∀ a y, eval (u y) (a.elim Q fun I => ∏ l, X (I l)) = g a y := ⟨_, fun _ _ => rfl⟩
  simp only [hg]
  obtain ⟨m, l, e, e1, e2, w694113⟩ := v072991 g
  have nz : ∀ y, ∃ i, (∃ b, e i = .inl b) ∧ g (e i) y ≠ 0 := fun y => by_contra fun z => (h y).elim fun i v =>
    v ((hg (.inl i) y).trans (w728920 (w694113 i) (by rintro _ ⟨i, s, rfl⟩; exact by_contra fun x => z ⟨i, s, x⟩)))
  obtain ⟨t, t0, t1⟩ := w521833 (x := fun i => g (e i) y₀) fun z => (nz y₀).elim fun i v => v.2 (congrFun z i)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at l
  refine ⟨m, l, e, t, t0, fun θ hθ => ?_⟩
  obtain rfl : θ = fun y i => t * g (e i) y := funext fun y => funext (hθ y)
  refine ⟨(w479638 t0).1 e1, t1, fun y => (nz y).imp fun i v => ⟨v.1, mul_ne_zero t0 v.2⟩, fun i P p => w825111 u _ (fun I => ?_) p⟩
  rw [show (fun y => ∏ l, u y (I l)) = g (.inr I) from funext fun y => by rw [← hg, Sum.elim_inr, map_prod]; simp only [eval_X]]
  exact (w479638 t0).2 (e2 (.inr I))
end w399838.w561525.w523430
