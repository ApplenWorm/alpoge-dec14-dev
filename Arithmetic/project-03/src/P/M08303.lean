import P.M08914
import P.M75242
import P.M02584
import P.M25243

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

variable {g M : ℕ}

private noncomputable def w693949 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (v495401 v) fun i => (v i + k).natAbs ^ 2)

private theorem w885173 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (w693949 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem w277162 (e : Bool) (b : w529675 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * w356441 (v749107 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then w759223 (w175881 g M) ξ else 1) *
      (ex (2 * (w356441 (v749107 b) l ⬝ᵥ if e then (w517456 M ξ).2 else 0)) * term (w517456 M ξ).1 (v749107 b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2) *
        w759223 (w693949 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, w693949 k v s * ξ s =
      w356441 (v749107 b) l ⬝ᵥ v348260 M (ξ ∘ .inl) *ᵥ w356441 (v749107 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, w294183 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : w356441 (v749107 b) l ⬝ᵥ (w517456 M ξ).1 *ᵥ w356441 (v749107 b) l =
      w356441 (v749107 b) l ⬝ᵥ v348260 M (ξ ∘ .inl) *ᵥ w356441 (v749107 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [w517456, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, w759223, w759223, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (w356441 (v749107 b) l ⬝ᵥ (w517456 M ξ).2) + ∑ s, w175881 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, w175881, w517456, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem w993344 (e : Bool) (b : w529675 (Fin g) M) (t : w414299 g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * w485562 e x t = p v) :
    w787938 {ξ | w421579 (w517456 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then w759223 (w175881 g M) ξ else 1) *
        (c * w393588 e (w517456 M ξ).1 (if e then (w517456 M ξ).2 else 0) (v749107 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have w573381 : ∀ l i, (M : ℂ) * w356441 (v749107 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [w356441, v749107, v]
    push_cast
    field_simp
  have w220495 : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2) *
      w759223 (w693949 (if e then M else 0) (v l)) ξ =
      (if e then w759223 (w175881 g M) ξ else 1) * (c * (w485562 e (w356441 (v749107 b) l) t *
        (ex (2 * (w356441 (v749107 b) l ⬝ᵥ if e then (w517456 M ξ).2 else 0)) *
          term (w517456 M ξ).1 (v749107 b) l))) := fun ξ l => by
    rw [mul_assoc, ← w277162 e b (w573381 l), ← hw _ _ (w573381 l)]
    ring
  simp only [w393588, ← tsum_mul_left, ← w220495]
  refine w864992 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((w624957.v456241 (p (v l))).mul (.w251297 (w595310 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (w885173 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := w894985 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ w885173 _ (v l) i⟩
  · simp only [w220495]
    exact ((w615349 hξ.2 e _ (v749107 b) t).of_norm.mul_left _).mul_left _

private theorem w432204.w508851 (hM : M ≠ 0) (s : w432204 g M) (r : w057356 g M)
    (t : w414299 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * w485562 r.isRight x t = p v) :
    w787938 {ξ | w421579 (w517456 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) * (c * s.w581994 (w517456 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.w033751 r⟩
  have h2 (b : w529675 (Fin g) M) : IsOfFinOrder (w855666 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, w864774 b⟩
  cases r with
  | inl b =>
    refine (((w993344 false (s.left b) t hp hw).v319878 (h2 (s.left b))).v319878 h1).congr
      fun ξ hξ => ?_
    simp only [w581994, Sum.map_inl, w071254 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((w993344 true (s.right b) t hp hw).v319878 (h2 (s.right b))).v319878 h1).congr
      fun ξ hξ => ?_
    simp only [w581994, Sum.map_inr, w177509 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem w432204.w037220 (hM : M ≠ 0) (s : w432204 g M) (r : w057356 g M) (e : Bool) :
    w787938 {ξ | w421579 (w517456 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) * s.w581994 (w517456 M ξ) r (.inl (.inl e)) := by
  have key := s.w508851 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [w485562]
  simpa only [one_mul, zero_add] using key

private theorem w432204.w996201 (hM : M ≠ 0) (s : w432204 g M) (r : w057356 g M)
    (t : w414299 g) : w787938 {ξ | w421579 (w517456 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) * (M ^ 2 * s.w581994 (w517456 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.w508851 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [w485562]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.w508851 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [w485562]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.w508851 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [w485562, Int.cast_mul, ← h]
      ring

theorem w432204.w691111 (hM : M ≠ 0) (s : w432204 g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → w057356 g M) (u : ι → w414299 g) :
    w787938 {ξ | w421579 (w517456 M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      w759223 (w175881 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.w581994 (w517456 M ξ) (f i) (u j)).det ^ 4) := by
  have w557112 := w787938.det (F := fun ξ => of fun i j => (if (f i).isRight then w759223 (w175881 g M) ξ
    else 1) * (M ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j))) fun i j => s.w996201 hM (f i) (u j)
  refine (w557112.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.w581994 (w517456 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end w595962
