import P.M01072
import P.M87142
import P.M52667
import P.M45754

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.U
open MvPolynomial w399838.K w399838.U.w313887 Set
open w810138.F (w357546)
open w056784 (w992178)
open w581521.v568754 (w615984)

def w499655 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, w524132 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (v665522 (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ (P : MvPolynomial _ ℂ) (k : ℕ), P ≠ 0 ∧ k ≤ A 45 R ∧ P.IsHomogeneous k ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ z, w123946 (A 45 R) z → σ z = z) → ∀ m, σ (P.coeff m) = P.coeff m) ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, w810138.F.v827334 X θ 𝒯 → w810138.F.w989219 X (w357546 θ) V → w810138.F.dim X (w357546 θ) V = v →
      w992178 θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
theorem w481178 (h : w410146) : w499655 := fun κ _ v d j R b h1 h2 h3 c => let ⟨P, a, ⟨⟨k, l, w⟩, q⟩, e⟩ := h κ v d j R b h1 h2 h3 c
  ⟨P, k, a, l.trans ((w975141 b).up (i := 1) (j := 45)), w, fun σ _ m => (q m).elim fun r t => t ▸ map_ratCast σ r, e⟩

theorem w584159 {σ : Type} {P : MvPolynomial σ ℂ} (h : P ≠ 0) : ∃ x, eval x P ≠ 0 :=
  not_forall.1 fun z => h (MvPolynomial.funext fun x => (z x).trans (map_zero _).symm)
theorem v253188 (fl : w663842) {α : Type} [v405338 ℂ α] {R : ℕ} (b : w524132 R) {S : α → Prop} (h : w671894 R S) {a : α}
    (g : AlgebraicIndependent (algebraicClosure ℚ ℂ) (v405338.e (K := ℂ) a)) (n : ¬ S a) : ∃ f ≠ 0, ∀ x, S x → ev (K := ℂ) x f = 0 := by
  classical
  have f : {P : MvPolynomial (v405338.ι ℂ α) ℂ | v071449 R P}.Finite := Finite.of_injOn (t := pi univ fun _ => {z | w123946 R z})
    (f := fun P (m : v405338.ι ℂ α → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (fun P p m _ => p.2 _)
    (fun P p Q q e => MvPolynomial.funext fun x => by simp only [w497158 p.1, w497158 q.1, congrFun e])
    (Finite.pi fun _ => (fl R _ b fun _ => id).1)
  refine ⟨∏ p ∈ f.toFinset.offDiag, (p.1 - p.2), Finset.prod_ne_zero_iff.2 fun p u => sub_ne_zero.2 (Finset.mem_offDiag.1 u).2.2,
    fun x s => by_contra fun z => n (h () x () a (fun P Q p q => ⟨fun e => congrArg _ (by_contra fun t => z ?_), fun e => ?_⟩) s)⟩
  · exact (map_prod (eval _) _ _).trans (Finset.prod_eq_zero (i := (P, Q)) (by simp [p, q, t]) ((map_sub _ _ _).trans (sub_eq_zero.2 e)))
  · have k : ∀ z : ℂ, w123946 R z → z ∈ algebraicClosure ℚ ℂ := fun z ⟨T, t, _, _, o⟩ => mem_algebraicClosure_iff.2
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨T, t, o⟩)
    obtain ⟨T, t⟩ := (w399838.w558391.w310772 (P := P - Q)).2 fun m => coeff_sub _ m P Q ▸ sub_mem (k _ (p.2 m)) (k _ (q.2 m))
    obtain rfl := algebraicIndependent_iff.1 g T ((eval_map _ _ T).symm.trans ((congrArg _ t).trans ((map_sub _ _ _).trans (sub_eq_zero.2 e))))
    exact congrArg _ (sub_eq_zero.1 (t.symm.trans (map_zero _)))
theorem v469795 (f : w299695.w747705.K.w409063) {B κ : Type} [Fintype κ] {Y V : Set B} {θ : B → κ → ℂ} {𝒯} (m : w810138.F.v827334 Y θ 𝒯)
    (h : w810138.F.w989219 Y (w357546 θ) V) {v : ℕ} (d : w810138.F.dim Y (w357546 θ) V = v) : ∃ e : Fin (v + 1) → κ,
      ∀ P k, P ≠ 0 → IsHomogeneous P k → ∃ y ∈ V, eval (θ y ∘ e) P ≠ 0 := by
  cases v with
  | zero =>
    obtain ⟨y, u⟩ := h.2.1
    obtain ⟨c, a⟩ := Function.ne_iff.1 (m.ne y (w532059.w042137 h.1 u))
    refine ⟨fun _ => c, fun P k p w => ⟨y, u, fun z => (w584159 p).elim fun x t => t ?_⟩⟩
    rw [show x = (x 0 / θ y c) • (θ y ∘ fun _ => c) from funext fun i => (congrArg x (Subsingleton.elim (α := Fin 1) i 0)).trans
      (div_mul_cancel₀ _ a).symm, w615984 w, z, mul_zero]
  | succ v =>
    by_contra! n
    exact (Nat.lt_succ_self v).not_ge (d.ge.trans (w399838.F.w610785 f m h n))
theorem v187697 {B κ : Type} {Y V : Set B} {θ : B → κ → ℂ} {j k l : ℕ} (u : w810138.F.w989219 Y (w357546 θ) V) {P : MvPolynomial (Fin j → κ) ℂ}
    (w : P.IsHomogeneous k) {g : MvPolynomial κ ℂ} (hg : g.IsHomogeneous l) {y} (w223984 : y ∈ V) (y2 : eval (θ y) g ≠ 0) (n : w532059.w070671 θ V P)
    (S : Finset (Fin j)) : ∃ τ : Fin j → B, (∀ i, τ i ∈ V) ∧ eval (w532059.w857491 θ τ) P ≠ 0 ∧ ∀ i ∈ S, eval (θ (τ i)) g ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact n.imp fun _ a => ⟨a.1, a.2, nofun⟩
  | insert i S _ ih =>
    obtain ⟨τ, a1, a2, a3⟩ := ih
    obtain ⟨H, w747348, w583709⟩ := w532059.w367446 θ w τ i
    obtain ⟨t, c1, c2, w915672⟩ := w532059.both u w747348 hg (a1 i) w223984 (by rwa [w583709, Function.update_eq_self]) y2
    refine ⟨_, w532059.w215508 a1 i c1, w583709 t ▸ c2, fun o t => ?_⟩
    rw [Function.update_apply]
    split_ifs with z
    exacts [w915672, a3 o ((Finset.mem_insert.1 t).resolve_left z)]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (v d : ℕ) {j N : ℕ} (c : Fin N → Fin j → κ)
def Val (z : Fin N → ℂ) : Prop := ∃ e : Fin (v + 1) → κ, ∃ (s : ℂ) (a : κ → (Fin (v + 2) → Fin (d + 1)) → ℂ) (y t : Fin j → κ → ℂ),
  (∀ l, z l = s * ∏ i, y i (c l i)) ∧ ∀ i, y i (e 0) = 1 ∧ ∀ o, ∑ m, a o m * (y i o ^ (m 0 : ℕ) * ∏ l, y i (e l) ^ (m l.succ : ℕ)) = 0 ∧
    ¬ ∑ m, a o m * (t i o ^ (m 0 : ℕ) * ∏ l, y i (e l) ^ (m l.succ : ℕ)) = 0
theorem w624519 {K : Type} [Field K] [Algebra K ℂ] {z} (h : Val v d c z) (g : AlgebraicIndependent K z) :
    N ≤ Fintype.card κ * (d + 1) ^ (v + 2) + j * v + 1 := by
  obtain ⟨e, s, a, y, t, h1, h2⟩ := h
  let G := range fun o : Option ((κ × (Fin (v + 2) → Fin (d + 1))) ⊕ Fin j × Fin v) =>
    o.elim s (Sum.elim (fun p => a p.1 p.2) fun p => y p.1 (e p.2.succ))
  have k : ∀ i l, y i (e l) ∈ Algebra.adjoin K G := fun i => Fin.cases ((h2 i).1 ▸ one_mem _) fun l =>
    Algebra.subset_adjoin ⟨some (.inr (i, l)), rfl⟩
  have r : range z ⊆ (AlgebraicIndependent.matroid K ℂ).closure G := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    refine forall_mem_range.2 fun l => h1 l ▸ mul_mem (Subalgebra.algebraMap_mem _ (⟨s, Algebra.subset_adjoin ⟨none, rfl⟩⟩ :
      Algebra.adjoin K G)) (prod_mem fun i _ => ?_)
    have q : ∀ x : ℂ, Polynomial.aeval x (∑ m : Fin (v + 2) → Fin (d + 1), Polynomial.monomial (m 0 : ℕ) (⟨_, mul_mem
      (Algebra.subset_adjoin ⟨some (.inl (c l i, m)), rfl⟩) (prod_mem fun n (_ : n ∈ Finset.univ) => pow_mem (k i n) (m n.succ : ℕ))⟩ :
        Algebra.adjoin K G)) = ∑ m, a (c l i) m * (x ^ (m 0 : ℕ) * ∏ n, y i (e n) ^ (m n.succ : ℕ)) := fun x =>
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => (Polynomial.aeval_monomial x).trans ((mul_assoc _ _ _).trans
        (congrArg _ (mul_comm _ _))))
    exact ⟨_, fun o => ((h2 i).2 _).2 ((q _).symm.trans ((congrArg _ o).trans (map_zero _))), (q _).trans ((h2 i).2 _).1⟩
  have := ((Matroid.Indep.encard_le_eRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 g.to_subtype_range) r).trans_eq
    (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans (image_univ ▸ encard_image_le _ _))
  rw [g.injective.encard_range] at this
  simp only [encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le] at this
  simpa using this

theorem w062119 (f : w299695.w747705.K.w409063) (w001567 : w660895) (w296653 : w879633) (fl : w663842) : w499655 := fun κ _ v d j R b h1 h2 h3 c => by
  classical
  by_cases l : Fintype.card κ < v + 1
  · refine ⟨1, 0, one_ne_zero, Nat.zero_le _, isHomogeneous_one _ _, fun σ _ m => by rw [coeff_one]; split_ifs <;> simp,
      fun B Y θ 𝒯 V m w w269440 _ _ _ => ?_⟩
    obtain ⟨e, h⟩ := v469795 f m w w269440
    obtain ⟨x, y, n, o⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simpa using l)
    obtain ⟨_, -, t⟩ := h (X x - X y) 1 (sub_ne_zero.2 (X_injective.ne n)) ((isHomogeneous_X ℂ x).sub (isHomogeneous_X ℂ y))
    simp [o] at t
  have := w296653.w975141 b
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨h1⟩
  have : w219439 (w975141 b) d 0 := ⟨h2⟩
  have : w219439 (w975141 b) j 0 := ⟨h3⟩
  have : w219439 (w975141 b) v 0 := ⟨le_trans (by omega) h1⟩
  have : w219439 (w975141 b) (v665522 (Fintype.card κ) d) 4 := ⟨by rw [v665522]; exact o097893 _ _ _⟩
  have w685942 : w671894 (A 36 R) fun p : Unit × _ => Val v d c p.2 := by unfold Val; exact w946645 (w975141 b) 36
  obtain ⟨z, g⟩ := (f.w464591 w810138.F.w340002 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype).2
    (v665522 (Fintype.card κ) d + j * v + 2)
  have i : Function.Injective (Sum.elim Empty.elim Prod.fst : Empty ⊕ Fin (v665522 (Fintype.card κ) d + j * v + 2) × Unit → _) := by
    rintro (⟨⟨⟩⟩ | x) (⟨⟨⟩⟩ | y) e
    exact congrArg _ (Prod.ext e rfl)
  have q : ∀ x : Fin (v665522 (Fintype.card κ) d + j * v + 2) → ℂ, v405338.e (K := ℂ) ((), x) = x ∘ Sum.elim Empty.elim Prod.fst := fun x =>
    funext (Sum.rec nofun fun _ => rfl)
  obtain ⟨T, t0, t1⟩ := v253188 fl ((w975141 b).w774495 36) w685942 (a := ((), z)) (q z ▸ g.comp _ i) fun w => by
    have := w624519 v d c w g
    have := Nat.mul_le_mul_left (Fintype.card κ) (Nat.pow_le_pow_right d.succ_pos (show v + 2 ≤ Fintype.card κ + 1 by omega))
    simp only [v665522, Nat.succ_eq_add_one] at *
    omega
  obtain ⟨P, ⟨p1, p2⟩, p0⟩ : ∃ P ∈ {f ∈ vanishingIdeal ℂ {x | Val v d c x} | v071449 (A 9 (A 36 R)) f}, P ≠ 0 := by
    by_contra! n
    exact t0 (rename_injective _ i ((Ideal.span_eq_bot.2 n).le ((((w001567 Unit _ _ _ () ((w975141 b).w774495 36) (o097893 _ _ _) (o097893 _ _ _) w685942).2 _
      (mem_insert _ _)).2 nofun).le fun x w => (eval_rename _ x T).trans ((congrArg (eval · T) (q x).symm).trans (t1 _ w)))
        |>.trans (map_zero _).symm))
  rw [show A 9 (A 36 R) = A 45 R from (Function.iterate_add_apply _ 9 36 R).symm] at p2
  obtain ⟨k, w456038, w450000⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne p0)
  have w := homogeneousComponent_isHomogeneous k P
  refine ⟨_, k, w450000, (Finset.mem_range_succ_iff.1 w456038).trans p2.1, w, fun σ o m => by
    rw [coeff_homogeneousComponent]; split_ifs; exacts [o _ (p2.2 m), map_zero σ], fun B Y θ 𝒯 V m u w269440 dg p r => by_contra fun n => ?_⟩
  obtain ⟨e, h⟩ := v469795 f m u w269440
  choose Q q0 w087246 w105579 using fun o => dg (Fin.cons o e)
  choose n' n1 w570428 using fun o => (w087246 o).1
  choose x x0 using fun o => w584159 (mul_ne_zero (X_ne_zero (Fin.succ 0)) (q0 o))
  simp only [map_mul, eval_X, mul_ne_zero_iff] at x0
  have s : ∀ o (y : Fin (v + 1) → ℂ), eval y (aeval (Fin.cons (C (x o 0 / x o (Fin.succ 0)) * X 0) X : Fin (v + 2) → _) (Q o)) =
      eval (Fin.cons (x o 0 / x o (Fin.succ 0) * y 0) y : Fin (v + 2) → ℂ) (Q o) := fun o y =>
    (comp_aeval_apply _ (aeval y) _).trans (congrArg (aeval · (Q o)) (funext (Fin.cases (by simp) fun _ => by simp)))
  have hg := (isHomogeneous_X ℂ 0).mul (IsHomogeneous.prod Finset.univ _ _ fun o _ => (w570428 o).aeval
    (Fin.cons (C (x o 0 / x o (Fin.succ 0)) * X 0) X : Fin (v + 2) → MvPolynomial (Fin (v + 1)) ℂ)
      (Fin.cases (isHomogeneous_C_mul_X _ _) (isHomogeneous_X ℂ)))
  obtain ⟨y, w223984, y2⟩ := h _ _ (mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.2 fun o _ t => (x0 o).2 (by
    have := s o (Fin.tail (x o))
    rwa [t, map_zero, Fin.tail, div_mul_cancel₀ _ (x0 o).1, Fin.cons_self_tail, eq_comm] at this))) hg
  rw [← eval_rename] at y2
  obtain ⟨τ, a1, a2, a3⟩ := v187697 u (w.rename_isHomogeneous (f := c)) (hg.rename_isHomogeneous (f := e)) w223984 y2
    ⟨p, r, by rwa [eval_rename]⟩ Finset.univ
  simp only [eval_rename, map_mul, map_prod, eval_X, s, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Function.comp_apply] at a2 a3
  have w160708 := fun o y => (w497158 ((w570428 o).totalDegree_le.trans (n1 o)) y).symm
  simp only [Fin.prod_univ_succ (n := v + 1)] at w160708
  refine a2 (w025971 (fun t _ => p1 _ ⟨e, t * ∏ i, θ (τ i) (e 0), _, fun i => (θ (τ i) (e 0))⁻¹ • θ (τ i),
    fun _ o => x o 0 / x o (Fin.succ 0), fun l => ?_, fun i => ⟨inv_mul_cancel₀ (a3 i).1, fun o => ⟨(w160708 o ((θ (τ i) (e 0))⁻¹ •
      (θ (τ i) ∘ Fin.cons o e))).trans ((w615984 (w570428 o) _ _).trans (mul_eq_zero_of_right _ (w105579 o _ (a1 i)))), fun z => (a3 i).2 o ?_⟩⟩⟩)
    (Finset.mem_range.1 w456038))
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (t * ·) (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => (mul_inv_cancel_left₀ (a3 i).1 (θ (τ i) (c l i))).symm :)
  · refine Eq.trans (congrArg (eval · (Q o)) (funext (Fin.cases (mul_comm _ _) fun l => (mul_inv_cancel_left₀ (a3 i).1 _).symm)))
      ((w615984 (w570428 o) (θ (τ i) (e 0)) (Fin.cons (x o 0 / x o (Fin.succ 0)) fun l => ((θ (τ i) (e 0))⁻¹ • θ (τ i)) (e l))).trans
        (mul_eq_zero_of_right _ ((w160708 o _).symm.trans z)))

end w399838.U
