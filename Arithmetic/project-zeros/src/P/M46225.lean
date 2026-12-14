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
  refine (w380618 _ _).2 fun j => ?_
  rw [show (fun _ : Unit => v089970 M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [w830422, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((w380618 _ _).1 hx i)

theorem w356671 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : v089970 M.W t x ∈ (w264436 fun _ : ι => S).1) : x ∈ (w264436 fun _ : ι => S).1 := by
  have h := w539904 t⁻¹ hx
  rwa [w240270, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), v834731] at h

theorem w300050 (t : Matrix κ ι K) (A : M.Sub ι) : w553964 (M := M) (A.map t) ≤ w553964 A := by
  linarith [w361357 t A, w847496 (A ⊓ v747052.Sub.v663963 t ⊥)]

theorem w572367 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    w553964 A ≤ w553964 (M := M) (A ⊓ Z.v663963 t) + w553964 B := by
  have h₂ := w361357 t (A ⊓ Z.v663963 t)
  rw [v747052.Sub.w394889, inf_assoc, inf_eq_right.2 (v747052.Sub.v698166 t bot_le)] at h₂
  linarith [w361357 t A, w863387 (A.map t) Z, w863387 B Z, w847496 (B ⊓ Z),
    w168669 (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem w024307 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : v522024.v347674 g A e ≤ v522024.v347674 g' A e := by
  have hl : w881701 g 0 = C c * w881701 g' 0 := by
    simp only [w881701, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := v522024.w589120 g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * w881701 g 1 ^ (e - 1 - i), v522024.w570408 ?_, ?_⟩
  · rwa [v522024.w725033, v747052.Sub.v117787] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact v522024.w628479 g 1 _
  · rw [LinearMap.id_apply, v522024.v072991, hl, mul_pow, id]; ring

theorem w424093 {a : w889322 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).v663963 (w271316 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    w553964 (a e) ≤ ∑ r ∈ Finset.range e, w553964 (M := M) ((a (r + 1)).map (w781849 p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, w629957]
  | succ e ih =>
    have hk : a (e + 1) ⊓ v663963 (w781849 p (e + 1)) ⊥ =
        (v663963 (w271316 p.2 (-p.1) e) (a (e + 1))).map (w271316 p.2 (-p.1) e) := by
      rw [w599708 hp, inf_comm, ← v747052.Sub.w394889, top_inf_eq]
    have h₁ := w361357 (w781849 p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [w300050 (w271316 p.2 (-p.1) e) (v663963 (w271316 p.2 (-p.1) e) (a (e + 1))),
      w168669 (h e)]

theorem w591810 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    w781849 (s, 1) e' * w165934 q e e' = q.eval s • w781849 (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, w781849, w165934, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : v999155 M k)

def w300947 (i : ℕ) : K[X] := ∏ v, w881701 (D.g v) 0 ^ i

theorem v641370 (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, w881701 (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => v522024.w628479 (D.g v) 0 i

theorem w671024 (i : ℕ) : (w300947 D i).natDegree ≤ k * i := by
  simpa [w300947] using v641370 D Finset.univ i

def w731930 (S : M.Sub Unit) (i : ℕ) : w889322 M := fun e =>
  (D.w915440 (k * i + e) ⊓ w264436 fun _ => S).v663963 (w165934 (w300947 D i) e (k * i + e))

theorem w599482 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (w264436 fun _ => S).1)
    (hx : ∀ v, x ∈ (v522024.v347674 (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (w731930 D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, w539904 _ hS⟩
  rw [v999155.w915440, ← Finset.inf_univ_eq_iInf, v747052.Sub.w257107, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := v522024.w589120 (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (w300947 D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, w881701 (D.g w) 0 ^ i) * w881701 (D.g v) 1 ^ (e - 1 - r),
      v522024.w570408 ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (v641370 D _ i)
      (v522024.w628479 (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, w300947, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), v522024.v072991,
      pow_add]; ring

private theorem w096574 {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    w165934 v e' e'' * w165934 u e e' = w165934 (v * u) e e'' := by
  rw [v522024.w756317, v522024.w756317, v522024.w756317,
    v522024.w117528 _ _ _ fun i hi => v522024.w069733 le_rfl (v522024.w400986 hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem w687354 : ∃ s : K, ∀ v, (w881701 (D.g v) 0).eval s ≠ 0 := by
  have w713276 : ∏ v, w881701 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ w573381 => D.det v (by
    have h₀ := congrArg (coeff · 0) w573381
    have h₁ := congrArg (coeff · 1) w573381
    simp [w881701] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact w713276 (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem w622991 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w553964 (w731930 D S i e) ≤ ∑ r ∈ Finset.range e, w553964 (M := M) (S ⊓ (D.v565840.v892529 p).step (D.w492462 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := w687354 D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (w300947 D i).eval s ≠ 0 := by simp [w300947, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.w932892 (-s, -1) := ⟨by simp,
    fun v w573381 => hs v (by
      simp only [v999155.v957874] at w573381
      simp [w881701]
      linear_combination -w573381)⟩
  have w577065 : ∀ e, (w731930 D S i (e + 1)).v663963 (w271316 1 (-s) e) ≤ w731930 D S i e := fun e => by
    have hc : w165934 (w300947 D i) (e + 1) (k * i + e + 1) * w271316 1 (-s) e =
        w271316 1 (-s) (k * i + e) * w165934 (w300947 D i) e (k * i + e) := by
      rw [w132857, w132857,
        w096574 _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        w096574 _ (by linarith [w671024 D i]), mul_comm (w300947 D i)]
    rw [w731930, w731930, ← add_assoc, v747052.Sub.v915491, hc, ← v747052.Sub.v915491, v747052.Sub.v584414,
      D.w933833 hoff,
      w889322.w878201 S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (w424093 hq w577065 e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : w657597 M := (D.w629235 n).v467638 (w657597.const S)
  have w107972 : (w731930 D S i (r + 1)).map (w781849 (s, 1) (r + 1)) ≤ b.v892529 (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (w781849 (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (v089970 M.W (w781849 (s, 1) (r + 1)) f), ← w744018,
      ← w591810 s (by linarith [w671024 D i] : r + 1 + _ ≤ n), ← w240270]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.w194391 le_rfl) : D.w915440 n ⊓ _ ≤ _) hf, rfl⟩
  have w423081 : b.v892529 p ≤ S ⊓ (D.v565840.v892529 p).step (D.w492462 - (k * i + r : ℕ)) := by
    have hidx : D.v498322 ((D.w492462 : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [v999155.v498322, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.w567093, hidx, inf_comm]
    exact le_inf (w657597.v422210 (w657597.v186788.2 fun _ => inf_le_left) p)
      ((w657597.v422210 (w657597.v186788.2 fun _ => inf_le_right) p).trans (w657597.w166962 S p).le)
  calc _ ≤ w553964 (b.v892529 (s, 1)) := w168669 w107972
    _ = w553964 (b.v892529 p) := by rw [w657597.w453610 b hq, w657597.w453610 b hp]
    _ ≤ _ := w168669 w423081

end w776451
end w357961.w904492
