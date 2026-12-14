import Mathlib
set_option autoImplicit false

namespace w456828.C.w816299
open MvPolynomial Fintype
noncomputable section
variable {k ι κ σ τ : Type} [Field k] [Fintype ι] [Fintype κ]

def w573381 (h : ∀ {ι : Type} [Fintype ι], (ι → k) → ℝ) (P : ι → MvPolynomial σ k) : ℝ :=
  h fun p : Σ i, (P i).support => (P p.1).coeff p.2
structure w384056 (h : ∀ {ι : Type} [Fintype ι], (ι → k) → ℝ) : Prop where
  sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → k} {y : κ → k}, (∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) → h y ≤ h x
  mul : ∀ {ι : Type} [Fintype ι] (x y : ι → k), h (x * y) ≤ h x + h y
  lin : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι × κ → k) (x : κ → k), h (fun j => ∑ i, A (j, i) * x i) ≤ card κ + h A + h x
  smul : ∀ {ι : Type} [Fintype ι] (x : ι → k) {c : k}, c ≠ 0 → h (c • x) = h x
  one : h (fun _ : Unit => 1) = 0
  mono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (y : κ → k) (a : ℕ) (α : ι → κ →₀ ℕ), (∀ i, (α i).degree = a) →
    h (fun i => eval y (monomial (α i) 1)) ≤ a * h y
  small : ∀ {ρ κ : Type} [Fintype κ] (R : ρ → κ → k) {J : ℝ}, 0 ≤ J → (∀ i, h (R i) ≤ J) → ∀ v ≠ 0, (∀ i, R i ⬝ᵥ v = 0) →
    ∃ w ≠ 0, (∀ i, R i ⬝ᵥ w = 0) ∧ h w ≤ card κ * J + card κ ^ 2
  root : ∀ {q : MvPolynomial (Fin 3) k} {P : Fin 3 → MvPolynomial (Fin 2) k} {e m : ℕ}, q.IsHomogeneous e →
    (∀ i, (P i).IsHomogeneous m) → bind₁ P q ≠ 0 → ∀ t, eval t (bind₁ P q) = 0 →
    h t ≤ (3 * (m * e) + (e + 1) ^ 3 + (m * e + (m + 1) ^ 2) * e : ℕ) + (h (fun α : q.support => q.coeff α) + e * w573381 @h P)

theorem w350179 {G : MvPolynomial σ k} {e : ℕ} (g : G.IsHomogeneous e) {α : σ →₀ ℕ} (a : α ∈ G.support) : α.degree = e :=
  by_contra fun w => mem_support_iff.1 a (g.coeff_eq_zero w)
theorem v728609 [Fintype σ] {P : ι → MvPolynomial σ k} {e : ℕ} (g : ∀ i, (P i).IsHomogeneous e) :
    card (Σ i, (P i).support) ≤ card ι * (e + 1) ^ card σ := by
  classical
  rw [card_sigma]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  simpa using card_le_of_injective (fun (α : (P i).support) s => (⟨α.1 s, Nat.lt_succ_of_le
    ((α.1.le_degree s).trans_eq (w350179 (g i) α.2))⟩ : Fin (e + 1))) fun α β u => Subtype.ext (Finsupp.ext fun s =>
      congrArg Fin.val (congrFun u s))
theorem v891008 [Fintype σ] [DecidableEq σ] {G : MvPolynomial σ k} {e : ℕ} (g : G.IsHomogeneous e) :
    ∑ μ : σ → Fin (e + 1), G.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i) •
      (if ∑ i, (μ i : ℕ) = e then ∏ i, X i ^ (μ i : ℕ) else 0) = G := by
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_bij_ne_zero (fun μ _ _ => Finsupp.equivFunOnFinite.symm fun i => μ i)
    (fun μ _ n => mem_support_iff.2 (left_ne_zero_of_smul n)) (fun μ _ _ ν _ _ u => funext fun i => Fin.ext
      (congrFun (Finsupp.equivFunOnFinite.symm.injective u) i)) (fun α a n => ?_) fun μ _ n => ?_
  · have d := w350179 g a
    refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le ((α.le_degree i).trans_eq d)⟩, Finset.mem_univ _, ?_, by simp⟩
    rw [if_pos (α.degree_eq_sum.symm.trans d)]
    exact smul_ne_zero (by simpa using a) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_ne_zero i))
  · rw [if_pos (by_contra fun w => n (by rw [if_neg w, smul_zero])), monomial_eq, smul_eq_C_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
theorem v113546 [Fintype σ] (P : σ → MvPolynomial τ k) (G : MvPolynomial σ k) (j : τ) :
    pderiv j (bind₁ P G) = ∑ i, bind₁ P (pderiv i G) * pderiv j (P i) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p s a =>
    simp [a, add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite, mul_assoc]
def w854751 (P : ι → MvPolynomial (Fin 2) k) (t : Fin 2 → k) : Prop :=
  ¬ LinearIndependent k fun (s : Fin 2) (i : ι) => eval t (pderiv s (P i))
omit [Fintype ι] in
theorem w192767 {P : ι → MvPolynomial (Fin 2) k} {t} : w854751 P t ↔ ∃ a : Fin 2 → k, a ≠ 0 ∧
    ∀ i, ∑ s, a s * eval t (pderiv s (P i)) = 0 := by
  simp only [w854751, Fintype.not_linearIndependent_iff, _root_.funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ne_eq,
    not_forall, and_comm]
theorem w021802 (P : ι → MvPolynomial (Fin 2) k) (G : MvPolynomial ι k) (a t : Fin 2 → k) :
    ∑ s, a s * eval t (pderiv s (bind₁ P G)) =
      ∑ u, (∑ s, a s * eval t (pderiv s (P u))) * eval (fun i => eval t (P i)) (pderiv u G) := by
  simp only [v113546, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by
    rw [show eval t (bind₁ P (pderiv u G)) = _ from eval₂Hom_bind₁ _ _ _ _, mul_assoc, mul_comm (eval t _)]; rfl
theorem w854751.post {P : ι → MvPolynomial (Fin 2) k} {t} (c : w854751 P t) (G : τ → MvPolynomial ι k) : w854751 (fun i => bind₁ P (G i)) t :=
  let ⟨a, a0, e⟩ := w192767.1 c
  w192767.2 ⟨a, a0, fun i => by simp only [w021802, e, zero_mul, Finset.sum_const_zero]⟩
theorem w854751.comp {φ : Fin 2 → MvPolynomial (Fin 2) k} {G : τ → MvPolynomial (Fin 2) k} {t} (c : w854751 (fun i => bind₁ φ (G i)) t) :
    w854751 φ t ∨ w854751 G fun i => eval t (φ i) :=
  let ⟨a, a0, e⟩ := w192767.1 c
  (eq_or_ne (fun u => ∑ s, a s * eval t (pderiv s (φ u))) 0).imp (fun z => w192767.2 ⟨a, a0, congrFun z⟩)
    fun z => w192767.2 ⟨_, z, fun i => (w021802 _ _ _ _).symm.trans (e i)⟩
theorem w854751.smul {G : τ → MvPolynomial (Fin 2) k} {t} (c : w854751 G t) (x : k) : w854751 (fun i => C x * G i) t :=
  let ⟨a, a0, e⟩ := w192767.1 c
  w192767.2 ⟨a, a0, fun i => by simp only [pderiv_C_mul, map_mul, eval_C, mul_left_comm _ x, ← Finset.mul_sum, e, mul_zero]⟩
theorem w703466 {t : Fin 2 → k} : ¬ w854751 X t := fun c =>
  let ⟨a, a0, e⟩ := w192767.1 c
  a0 (funext fun i => by simpa [pderiv_X, Pi.single_apply, apply_ite] using e i)
def w211949 (e : ℕ) (P : ι → MvPolynomial σ k) : Prop := ∀ G : ι → MvPolynomial σ k, (∀ i, (G i).IsHomogeneous e) →
  (∀ i j, P i * G j = P j * G i) → ∃ t : k, ∀ i, G i = C t * P i
omit [Fintype ι] in
theorem v015178 [CharZero k] {P : ι → MvPolynomial (Fin 2) k} {m : ℕ} (m0 : 0 < m) (g : ∀ i, (P i).IsHomogeneous m) (p : w211949 m P)
    (n : ∃ i, eval ![1, 0] (P i) ≠ 0) : ∃ i j, pderiv 0 (P i) * pderiv 1 (P j) + -pderiv 1 (P i) * pderiv 0 (P j) ≠ 0 := by
  by_contra! w
  have e := fun i => (g i).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at e
  have m1 : (m : MvPolynomial (Fin 2) k) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨t, a⟩ := p (fun i => X 1 * pderiv 0 (P i)) (fun i => by
    have := (isHomogeneous_X k 1).mul ((g i).pderiv (i := 0))
    rwa [Nat.add_sub_cancel' m0] at this) fun i j => mul_left_cancel₀ m1 (by
      rw [← mul_assoc, ← mul_assoc (m : MvPolynomial (Fin 2) k), ← e, ← e]
      linear_combination (-X 1 ^ 2) * w i j)
  obtain ⟨i, n⟩ := n
  obtain rfl : t = 0 := by simpa [n] using congrArg (eval ![1, 0]) (a i)
  have : pderiv 0 (P i) = 0 := by simpa using a i
  simpa [this, n, m0.ne'] using congrArg (eval ![1, 0]) (e i)

namespace w384056
variable {h : ∀ {ι : Type} [Fintype ι], (ι → k) → ℝ} (H : w384056 @h) {P : ι → MvPolynomial σ k} {e m : ℕ} {J : ℝ}
include H
theorem w226452 {y : ι → k} (a : ∀ i, y i = 0 ∨ y i = 1) : h y ≤ 0 := (H.sub fun i => (a i).imp_right fun u => ⟨(), .inl u⟩).trans_eq H.one
theorem w964900 {y : κ → k} (a : ∀ b, y b = 0 ∨ ∃ i α, y b = (P i).coeff α ∨ y b = -(P i).coeff α) : h y ≤ w573381 @h P :=
  H.sub fun b => or_iff_not_imp_left.2 fun n =>
    let ⟨i, α, u⟩ := (a b).resolve_left n
    ⟨⟨i, α, mem_support_iff.2 fun z => n (by simpa [z] using u)⟩, u⟩
theorem v284890 (y : ι → ℕ) (a : ∀ i, y i ≤ m) : h (fun i => (y i : k)) ≤ m := by
  have := H.lin (fun p : ι × Fin m => if p.2 < y p.1 then 1 else 0) fun _ => 1
  have b := H.w226452 (y := fun p : ι × Fin m => if p.2 < y p.1 then 1 else 0) fun _ => by split_ifs <;> simp
  have c := H.w226452 (y := fun _ : Fin m => 1) fun _ => .inr rfl
  simp only [mul_one, Finset.sum_boole, Fin.card_filter_val_lt, fun i => min_eq_right (a i), card_fin] at this
  linarith
theorem v592540 [Fintype σ] (g : ∀ i, (P i).IsHomogeneous m) : w573381 @h (fun p : σ × ι => pderiv p.1 (P p.2)) ≤ w573381 @h P + (m + 1 : ℕ) :=
  le_of_eq_of_le (congrArg h (funext fun p => (coeff_pderiv _ _).trans (congrArg _ (Nat.cast_succ _).symm)))
    ((H.mul (fun p : Σ p : σ × ι, (pderiv p.1 (P p.2)).support => (P p.1.2).coeff (p.2.1 + Finsupp.single p.1.1 1))
      fun p => (p.2.1 p.1.1 + 1 : ℕ)).trans (add_le_add (H.w964900 fun p => .inr ⟨_, _, .inl rfl⟩) (H.v284890 _ fun p =>
        Nat.succ_le_succ (((p.2.1.le_degree _).trans_eq (w350179 (g _).pderiv p.2.2)).trans (Nat.sub_le _ _)))))
theorem v580090 (A B : ι → MvPolynomial σ k) : w573381 @h (fun _ : κ => ∑ l, A l * B l) ≤ card (Σ l, (A l).support) + w573381 @h B + w573381 @h A := by
  classical
  refine le_of_eq_of_le (congrArg h (funext fun p => ?_)) ((H.lin (fun p : (Σ _ : κ, (∑ l, A l * B l).support) ×
    Σ l, (A l).support => (monomial p.2.2.1 1 * B p.2.1).coeff p.1.2.1) fun p => (A p.1).coeff p.2).trans
      (add_le_add_left (add_le_add_right (H.w964900 fun p => ?_) _) _))
  · simp only [coeff_sum, Fintype.sum_sigma]
    generalize p.2.1 = γ
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [(A l).as_sum, ← Finset.sum_coe_sort, Finset.sum_mul, coeff_sum]
    exact Finset.sum_congr rfl fun α _ => by simp only [coeff_monomial_mul', one_mul, ite_mul, zero_mul, mul_comm ((A l).coeff _)]
  · rw [coeff_monomial_mul']
    split_ifs
    exacts [.inr ⟨_, _, .inl (one_mul _)⟩, .inl rfl]
theorem w474205 [Fintype σ] (g : ∀ i, (P i).IsHomogeneous e) (n : P ≠ 0) (a : τ → ι → k) (y : τ → σ → k) (w847787 : 0 ≤ J)
    (b : ∀ p, h (a p) + e * h (y p) ≤ J) (z : ∀ p, ∑ i, a p i * eval (y p) (P i) = 0) {c : ℕ} (hc : card ι * (e + 1) ^ card σ ≤ c) :
    ∃ G : ι → MvPolynomial σ k, G ≠ 0 ∧ (∀ i, (G i).IsHomogeneous e) ∧ (∀ p, ∑ i, a p i * eval (y p) (G i) = 0) ∧
      w573381 @h G ≤ c * J + c ^ 2 := by
  classical
  let G := fun (w : (Σ i, (P i).support) → k) i => ∑ α : (P i).support, monomial α.1 (w ⟨i, α⟩)
  let R := fun (p : τ) (x : Σ i, (P i).support) => a p x.1 * eval (y p) (monomial x.2.1 1)
  have d : ∀ p w, R p ⬝ᵥ w = ∑ i, a p i * eval (y p) (G w i) := fun p w => by
    simp only [R, G, dotProduct, Fintype.sum_sigma, map_sum, Finset.mul_sum, eval_monomial, one_mul, mul_assoc, mul_comm (w _)]
  have u : (G fun x => (P x.1).coeff x.2) = P := funext fun i =>
    (Finset.sum_coe_sort _ fun α => monomial α ((P i).coeff α)).trans (P i).as_sum.symm
  have f : ∀ w i α, (G w i).coeff α = if s : α ∈ (P i).support then w ⟨i, α, s⟩ else 0 := fun w i α => by
    simp only [G, coeff_sum, coeff_monomial]
    split_ifs with s
    · rw [Finset.sum_eq_single ⟨α, s⟩ (fun β _ v => if_neg fun x => v (Subtype.ext x)) (by simp), if_pos rfl]
    · exact Finset.sum_eq_zero fun β _ => if_neg fun x : β.1 = α => s (x ▸ β.2)
  obtain ⟨w, w579066, w247127, w187560⟩ := H.small R w847787 (fun p => ((H.mul (fun x : Σ i, (P i).support => a p x.1) _).trans (add_le_add
    (H.sub fun x => .inr ⟨x.1, .inl rfl⟩) (H.mono (y p) e _ fun x => w350179 (g _) x.2.2))).trans (b p))
    (fun x => (P x.1).coeff x.2) (fun v => n (by rw [← u, v]; exact funext fun i => by simp [G])) fun p => by rw [d, u, z]
  have := (Nat.cast_le (α := ℝ)).2 ((v728609 g).trans hc)
  refine ⟨G w, fun v => w579066 (funext fun x => ((f w x.1 x.2).trans (dif_pos x.2.2)).symm.trans (by rw [v]; rfl)),
    fun i => IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (w350179 (g i) α.2), fun p => (d p w).symm.trans (w247127 p),
    (H.sub fun x => ?_).trans (w187560.trans (by gcongr))⟩
  rw [f]
  split_ifs
  exacts [.inr ⟨_, .inl rfl⟩, .inl rfl]
theorem w606759 [Fintype σ] (g : ∀ i, (P i).IsHomogeneous e) (n : P ≠ 0) (p : w211949 e P) {Y : Set (σ → k)}
    (w902116 : ∀ G : MvPolynomial σ k, G.IsHomogeneous (e + e) → (∀ x ∈ Y, eval x G = 0) → G = 0) (w847787 : 0 ≤ J)
    (b : ∀ x ∈ Y, h (fun i => eval x (P i)) + e * h x ≤ J) {c : ℕ} (hc : card ι * (e + 1) ^ card σ ≤ c) :
    w573381 @h P ≤ c * J + c ^ 2 := by
  classical
  let a := fun (x : Y × ι × ι) l => (if l = x.2.2 then eval x.1.1 (P x.2.1) else 0) - if l = x.2.1 then eval x.1.1 (P x.2.2) else 0
  have d : ∀ x (v : ι → k), ∑ i, a x i * v i = eval x.1.1 (P x.2.1) * v x.2.2 - eval x.1.1 (P x.2.2) * v x.2.1 := fun x v => by
    simp [a, sub_mul]
  obtain ⟨G, w400965, w979360, G2, w792351⟩ := H.w474205 g n a (fun x => x.1.1) w847787 (fun x => le_trans (add_le_add_left (H.sub fun l => by
    simp only [a]
    split_ifs with u v v
    exacts [.inl (by rw [← u, ← v, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _) (b _ x.1.2)) (fun x => by rw [d, mul_comm, sub_self]) hc
  obtain ⟨t, u⟩ := p G w979360 fun i j => sub_eq_zero.1 (w902116 _ (((g i).mul (w979360 j)).sub ((g j).mul (w979360 i))) fun x y => by
    rw [map_sub, map_mul, map_mul]; exact (d (⟨x, y⟩, i, j) _).symm.trans (G2 _))
  refine (H.smul _ (c := t) fun v => w400965 (funext fun i => by simp [u, v])).ge.trans (le_trans (H.w964900 fun x => .inr ⟨x.1, x.2, .inl ?_⟩) w792351)
  rw [u, coeff_C_mul]; rfl
theorem w013419 [CharZero k] {P : ι → MvPolynomial (Fin 2) k} (m0 : 0 < m) (g : ∀ i, (P i).IsHomogeneous m) (p : w211949 m P)
    (n : ∃ i, eval ![1, 0] (P i) ≠ 0) {t} (c : w854751 P t) : h t ≤ 40 * m ^ 2 + 2 * w573381 @h P := by
  obtain ⟨i, j, w⟩ := v015178 m0 g p n
  let A : Fin 2 → _ := ![pderiv 0 (P i), -pderiv 1 (P i)]
  let B : Fin 2 → _ := ![pderiv 1 (P j), pderiv 0 (P j)]
  have a : ∀ l, (A l).IsHomogeneous (m - 1) := Fin.forall_fin_two.2 ⟨(g i).pderiv, (g i).pderiv.neg⟩
  have b : ∀ l, (B l).IsHomogeneous (m - 1) := Fin.forall_fin_two.2 ⟨(g j).pderiv, (g j).pderiv⟩
  have r := H.root (P := fun _ => ∑ l, A l * B l) (isHomogeneous_X k 0) (fun _ => IsHomogeneous.sum _ _ _ fun l _ => (a l).mul (b l))
    (by rwa [bind₁_X_right, Fin.sum_univ_two]) t (by
      obtain ⟨x, x0, z⟩ := w192767.1 c
      obtain ⟨s, x0⟩ := Function.ne_iff.1 x0
      have u := z i
      have v := z j
      refine (mul_eq_zero_iff_left x0).1 ?_
      simp only [Fin.sum_univ_two, bind₁_X_right, A, B, map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg] at u v ⊢
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · linear_combination eval t (pderiv 1 (P j)) * u - eval t (pderiv 1 (P i)) * v
      · linear_combination eval t (pderiv 0 (P i)) * v - eval t (pderiv 0 (P j)) * u)
  have d := H.v580090 (κ := Fin 3) A B
  have a1 : w573381 @h A ≤ _ := (H.w964900 fun x => .inr (by
    obtain ⟨l, α⟩ := x
    generalize α.1 = β
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    exacts [⟨(0, i), β, .inl rfl⟩, ⟨(1, i), β, .inr (coeff_neg _ _ _)⟩])).trans (H.v592540 g)
  have w747348 : w573381 @h B ≤ _ := (H.w964900 fun x => .inr (by
    obtain ⟨l, α⟩ := x
    generalize α.1 = β
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    exacts [⟨(1, j), β, .inl rfl⟩, ⟨(0, j), β, .inl rfl⟩])).trans (H.v592540 g)
  have x0 := H.w226452 (y := fun α : (X 0 : MvPolynomial (Fin 3) k).support => (X 0).coeff α.1) fun α => by
    rw [coeff_X]; split_ifs <;> simp
  have c1 := (Nat.cast_le (α := ℝ)).2 (v728609 a)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
  simp only [Nat.add_sub_cancel, card_fin, Nat.succ_eq_add_one, zero_add] at *
  push_cast at *
  nlinarith [m.cast_nonneg (α := ℝ)]
end w384056

theorem w059429 {V : Type} [SMul k V] {φ : V → V} (s : ∀ r (c : k) z, ∃ c' : k, φ^[r] (c • z) = c' • φ^[r] z) {Z : Set V} {l m n : ℕ}
    (w702372 : 0 < l) (a : ∀ y ∈ Z, ∀ c : k, c • y ∈ Z) (b : ∀ y, y ∈ Z ↔ φ^[l] y ∈ Z) {x y : V} {c : k} (u : x ∈ Z)
    (e : φ^[m] y = c • φ^[n] x) : ∃ r < l, φ^[r] y ∈ Z := by
  have i : ∀ j y, y ∈ Z ↔ φ^[l * j] y ∈ Z := fun j => by
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih => exact fun y => by rw [Nat.mul_succ, Function.iterate_add_apply, ← ih, ← b]
  obtain ⟨r, w⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_left n w702372)
  obtain ⟨c', v⟩ := s r c (φ^[n] x)
  refine ⟨(r + m) % l, Nat.mod_lt _ w702372, (i ((r + m) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, Function.iterate_add_apply, e, v, ← Function.iterate_add_apply, ← w]
  exact a _ ((i n x).1 u) _
theorem v385814 {δ p a m m' e x y c D : ℝ} (h : p * a ≤ m * x - D * c) (u : e * m' = δ * m) (v : e * x ≤ y + c) (m0 : 0 ≤ m')
    (w : m' ≤ D) (d : 2 ≤ δ) (c0 : 0 ≤ c) : p * δ * a ≤ m' * y - D * c := by
  have := mul_le_mul_of_nonneg_left v m0
  rw [← mul_assoc, mul_comm m', u] at this
  nlinarith [mul_le_mul_of_nonneg_left h (zero_le_two.trans d), mul_le_mul_of_nonneg_right w c0,
    mul_le_mul_of_nonneg_right d (mul_nonneg (m0.trans w) c0)]
theorem v073874 {p m m' x y c D B τ W : ℝ} (h : p * (m * x - D * (c * (τ + 1))) ≤ m' * y - D * (c * (τ + 1))) (p0 : 0 < p) (m1 : 1 ≤ m)
    (w : m' ≤ D) (w109557 : 0 ≤ D) (x0 : 0 ≤ x) (w253539 : 0 ≤ y) (c0 : 0 ≤ c) (b : y ≤ B * (p * W)) (t1 : 1 ≤ τ) (t : τ ≤ W) :
    x ≤ D * (2 * c + B) * W := by
  have := le_of_mul_le_mul_left ((h.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul w b w253539 w109557).trans_eq
    (show _ = p * (D * B * W) by ring))) p0
  nlinarith [mul_le_mul_of_nonneg_right m1 x0, mul_le_mul_of_nonneg_left (show τ + 1 ≤ 2 * W by linarith) (mul_nonneg w109557 c0)]
theorem w080042 {p τ U : ℝ} (p1 : 1 ≤ p) (t : 0 ≤ τ) : τ + U ≤ p * (τ + U / p) := by
  rw [mul_add, mul_div_cancel₀ _ (by positivity)]
  nlinarith
theorem w773159 {D S : ℝ} {a j : ℕ} (d : 1 ≤ D) (s : 1 ≤ S) : a * D ^ (j + 1) * (D * S) + (a * D ^ (j + 1)) ^ 2 ≤
    (a + a ^ 2) * D ^ (2 * j + 2) * S := by
  have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d (show j + 2 ≤ 2 * j + 2 by omega)) (show 0 ≤ a * S by positivity)
  have := mul_le_mul_of_nonneg_left s (show 0 ≤ a ^ 2 * D ^ (2 * j + 2) by positivity)
  ring_nf at *
  linarith
variable {D m e n a u b x : ℕ}
theorem v989661 (d : 1 ≤ D) (h : m ≤ D) (h' : e ≤ n) : 3 * (m * e) + (e + 1) ^ 3 + (m * e + (m + 1) ^ 2) * e ≤ (n + 2) ^ 3 * D ^ 2 := by
  have := Nat.le_self_pow two_ne_zero D
  calc _ ≤ 3 * (D ^ 2 * n) + (n + 1) ^ 3 * D ^ 2 + (D ^ 2 * n + (2 * D) ^ 2) * n := by
        rw [← mul_one ((e + 1) ^ 3)]; gcongr <;> omega
    _ ≤ _ := Nat.le.intro (k := (2 * n ^ 2 + 2 * n + 7) * D ^ 2) (by ring)
theorem v551004 (d : 1 ≤ D) (n1 : 1 ≤ n) (h : x ≤ n * (u * D ^ 6)) : D * (a + x) ≤ n * ((a + u) * D ^ 7) :=
  calc _ ≤ D * (n * (a * D ^ 6) + n * (u * D ^ 6)) := by
        gcongr; exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos d)).trans (Nat.le_mul_of_pos_left _ n1)
    _ = _ := by ring
theorem w570428 (d : 1 ≤ D) (w747348 : 1 ≤ b) : (n + 2) ^ 3 * D ^ 2 + (n * u + n * (156 * D ^ 4)) ≤ (n + 2) ^ 3 * ((u + 704 * b) * D ^ 6) := by
  have : n ≤ (n + 2) ^ 3 := (Nat.le_add_right _ _).trans (Nat.le_self_pow three_ne_zero _)
  calc _ ≤ (n + 2) ^ 3 * (b * D ^ 6) + ((n + 2) ^ 3 * (u * D ^ 6) + (n + 2) ^ 3 * (703 * b * D ^ 6)) := by
        rw [← one_mul (D ^ 2)]; gcongr <;> first | omega | exact Nat.le_mul_of_pos_right _ (Nat.pow_pos d)
    _ = _ := by ring
theorem w074350 (d : 1 ≤ D) (w747348 : 1 ≤ b) : (D + 2) ^ 3 * D ^ 2 + (72 * D ^ 6 + D * (156 * D ^ 4)) ≤ 1 * ((u + 704 * b) * D ^ 6) :=
  calc _ ≤ (3 * D) ^ 3 * D ^ 3 + (72 * D ^ 6 + D * (156 * D ^ 5)) := by gcongr <;> omega
    _ = 1 * (255 * D ^ 6) := by ring
    _ ≤ _ := by gcongr; omega

end
end w456828.C.w816299
