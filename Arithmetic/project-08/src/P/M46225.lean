module

public import P.M30052
public import P.M29584
public import P.M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w904492
namespace w776451
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w539904 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (w264436 fun _ : ι => S).1) :
    v089970 M.W t x ∈ (w264436 fun _ : κ => S).1 := by
  refine (w380618 _ _).2 fun k => ?_
  have e : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [w830422]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((w380618 _ _).1 hx i)

theorem w356671 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : v089970 M.W t x ∈ (w264436 fun _ : ι => S).1) : x ∈ (w264436 fun _ : ι => S).1 := by
  have := w539904 t⁻¹ hx
  rwa [w240270, Matrix.nonsing_inv_mul t ht.isUnit, v834731] at this

theorem w300050 (t : Matrix κ ι K) (A : M.Sub ι) : w553964 (M := M) (A.map t) ≤ w553964 A := by
  rw [w361357 t A]
  exact le_add_of_nonneg_right (w847496 _)

theorem w572367 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    w553964 A ≤ w553964 (M := M) (A ⊓ Z.v663963 t) + w553964 B := by
  have h₁ := w361357 t A
  have h₂ := w361357 t (A ⊓ Z.v663963 t)
  have h₃ := w863387 (M := M) (A.map t) Z
  have h₄ := w863387 B Z
  have h₅ := w168669 (M := M) (sup_le h le_sup_right)
  have h₆ := w847496 (B ⊓ Z)
  rw [w394889, inf_assoc, inf_eq_right.2 (v698166 t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem w024307 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : v522024.v347674 g A e ≤ v522024.v347674 g' A e := by
  have hl : w881701 g 0 = C c * w881701 g' 0 := by simp [w881701, h, mul_add, mul_assoc]
  have := v522024.w589120 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * w881701 g 1 ^ (e - 1 - i), v522024.w069733 (m := 0) (by rw [← C_pow, natDegree_C]) (v522024.w371739 g hi) le_rfl, by
      simp only [v522024.v072991, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [v522024.w725033, v747052.Sub.v117787] at this

theorem w424093 {a : w889322 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).v663963 (w271316 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    w553964 (a e) ≤ ∑ r ∈ Finset.range e, w553964 (M := M) ((a (r + 1)).map (w781849 p (r + 1))) := by
  induction e with
  | zero => rw [w791961 (a 0) ⊥, w629957, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, w361357 (w781849 p (e + 1)), w599708 hp, inf_comm, ← v116500]
    linarith [w300050 (w271316 p.2 (-p.1) e) ((a (e + 1)).v663963 (w271316 p.2 (-p.1) e)), w168669 (h e)]

theorem w591810 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    w781849 (s, 1) e' * w165934 q e e' = q.eval s • w781849 (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, w781849, w165934, this, mul_comm]

variable {k : ℕ} (D : v999155 M k)

def w300947 (i : ℕ) : K[X] := ∏ v, w881701 (D.g v) 0 ^ i

theorem v641370 (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, w881701 (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => v522024.w628479 _ 0 i).trans_eq (smul_eq_mul ..))

theorem w671024 (i : ℕ) : (w300947 D i).natDegree ≤ k * i := by
  simpa [w300947] using v641370 D Finset.univ i

def w731930 (S : M.Sub Unit) (i : ℕ) : w889322 M := fun e =>
  (D.w915440 (k * i + e) ⊓ w264436 fun _ => S).v663963 (w165934 (w300947 D i) e (k * i + e))

theorem w599482 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (w264436 fun _ => S).1)
    (hx : ∀ v, x ∈ (v522024.v347674 (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (w731930 D S i e).1 := by
  refine v205885.2 ⟨w042289.v048871.2 fun v => ?_, w539904 _ hS⟩
  refine v522024.w589120 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (w300947 D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := v641370 D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, v522024.w069733 hd (v522024.w371739 (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, w300947, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), v522024.v072991]
    ring

variable [Infinite K]

theorem w687354 : ∃ s : K, ∀ v, (w881701 (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, w881701 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [w881701, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem w622991 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w553964 (w731930 D S i e) ≤ ∑ r ∈ Finset.range e, w553964 (M := M) (S ⊓ (D.v565840.v892529 p).step (D.w492462 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := w687354 D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.w932892 (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [v999155.v957874] at h
    simp only [w881701, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := w671024 D i
  refine (w424093 hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : w165934 (w300947 D i) (e + 1) (k * i + e + 1) * w271316 1 (-s) e =
        w271316 1 (-s) (k * i + e) * w165934 (w300947 D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [w132857, v522024.w756317]
      rw [v522024.w117528 _ _ _ fun j hj => v522024.w069733 h₁ (v522024.w400986 hj) le_rfl,
        v522024.w117528 _ _ _ fun j hj => v522024.w069733 hd (v522024.w400986 hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (w300947 D i)]
    intro x hx
    have hx' : v089970 M.W (w271316 1 (-s) (k * i + e)) (v089970 M.W (w165934 (w300947 D i) e (k * i + e)) x) ∈
        (D.w915440 (k * i + e + 1) ⊓ w264436 fun _ => S).1 := by
      rw [w240270, ← comm, ← w240270]
      exact hx
    exact ⟨(D.w933833 (α := 1) (β := -s) hoff _).le hx'.1, (w889322.w878201 S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.w629235 (k * i + r + 1)).v467638 (w657597.const S)
    have h₁ : (w731930 D S i (r + 1)).map (w781849 (s, 1) (r + 1)) ≤ 𝔟.v892529 (s, 1) := by
      have hc : (w300947 D i).eval s ≠ 0 := by
        rw [w300947, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← w583701 hc.isUnit, ← w591810 s (e' := k * i + (r + 1)) (by omega), ← v747052.Sub.v708928]
      refine le_iSup_of_le (k * i + r + 1) (v146988 _ ((v142627 _ _).trans ?_))
      exact inf_le_inf_right _ (D.w194391 le_rfl)
    have h₂ : 𝔟.v892529 p ≤ S ⊓ (D.v565840.v892529 p).step (D.w492462 - (k * i + r : ℕ)) := by
      refine le_inf ((w657597.v422210 (fun _ => inf_le_right) p).trans_eq (w657597.w166962 S p)) ?_
      have : D.v498322 (D.w492462 - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [v999155.v498322, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [v999155.w567093, this]
      exact w657597.v422210 (fun _ => inf_le_left) p
    exact (w168669 h₁).trans (((𝔟.w453610 hs₀).trans (𝔟.w453610 hp).symm).trans_le (w168669 h₂))

end w776451
end w357961.w904492
