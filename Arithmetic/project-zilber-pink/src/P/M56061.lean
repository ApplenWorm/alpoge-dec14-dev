import P.M33457
import P.M02680

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w328453
open Matrix MvPolynomial Function
open w228282.w642562 (w468006)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def w682062 : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def w455305 (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (w455305 L a)
def w300491 (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma w227232 (h : a ∈ w682062 L) : aeval Subtype.val (w455305 L a) = a := invFun_eq h
lemma w672670 (h : a ∈ L) : a ∈ w682062 L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma w300491.w455305 (h : w300491 y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, w227232 (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma w300491.val (h : w300491 y) (a : L) : ev y a.1 = y a := by simpa using h.w455305 (X a)
lemma w300491.comp (h : w300491 y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ w682062 L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := w468006 (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => w328453.w455305 L (x i)) G
  simp only [w227232 (m _)] at this
  rw [show aeval x G = _ from this, h.w455305]
  exact (w468006 (aeval y) _ G).symm
lemma w300491.mul (h : w300491 y) (ha : a ∈ w682062 L) (hb : b ∈ w682062 L) : ev y (a * b) = ev y a * ev y b := by
  have := h.w455305 (w328453.w455305 L a * w328453.w455305 L b)
  rwa [map_mul, map_mul, w227232 ha, w227232 hb] at this
lemma w300491.v580090 (h : w300491 y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ w682062 L) (m' : ∀ i, x' i ∈ w682062 L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.w455305 (∑ i, w328453.w455305 L (x i) * w328453.w455305 L (x' i))
  simp only [map_sum, map_mul, w227232 (m _), w227232 (m' _)] at this
  exact this
lemma w300491.det (h : w300491 y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ w682062 L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure w503246 (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma w300491.w161593 {L : Set K} {y : L → F} (h : w300491 y) (u : AbsoluteValue F ℝ) : w503246 (w682062 L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.w455305 0, by simpa using congrArg u (h.w455305 1), by simpa using congrArg u (h.w455305 (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma w503246.v227210 (V : w503246 R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma w503246.pow (V : w503246 R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.v227210 (Finset.range n) fun _ => m
lemma w503246.v308409 (V : w503246 R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def w218667 (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def v592540 (x : Fin s → K) (b : Fin s) (q : K) : K := w218667 δ (update x b q) / w218667 δ x
def w857491 (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => v592540 δ x b (w857491 x l q)
def w046264 (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => w046264 L₀ n ∪ Set.image2 (fun x x' => w218667 δ x / w218667 δ x') {x | ∀ a, x a ∈ w046264 L₀ n} {x | ∀ a, x a ∈ w046264 L₀ n}
structure v568754 (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ w046264 δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ w046264 δ L₀ n) → v (w218667 δ x') ≤ v (w218667 δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (w046264 δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma v863220 (h : ∀ a, x a ∈ w046264 δ L₀ n) (h' : ∀ a, x' a ∈ w046264 δ L₀ n) : w218667 δ x / w218667 δ x' ∈ w046264 δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma w821652 (h : ∀ a, x a ∈ w046264 δ L₀ n) (hq : q ∈ w046264 δ L₀ n) (b a : Fin s) : update x b q a ∈ w046264 δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma w432523 (h : ∀ a, x a ∈ w046264 δ L₀ n) (hq : q ∈ w046264 δ L₀ n) (b : Fin s) : v592540 δ x b q ∈ w046264 δ L₀ (n + 1) :=
  v863220 (w821652 h hq b) h
lemma w647272 (h : ∀ a, x a ∈ w046264 δ L₀ n) (hq : q ∈ w046264 δ L₀ n) : ∀ l, w857491 δ x l q ∈ w046264 δ L₀ (n + l.length)
  | [] => hq
  | b :: l => w432523 (fun a => mono (Nat.le_add_right _ _) (h a)) (w647272 h hq l) b
lemma w193957 (h : w218667 δ x ≠ 0) (b : Fin s) (q : K) : v592540 δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [v592540, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma v388146 (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    w218667 δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * w218667 δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [w218667, w218667, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ w046264 δ L₀ n ∧ v (x' a) ≤ 1) : v (w218667 δ x') ≤ v (w218667 δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : v568754 δ L₀ w)
include S
lemma v568754.w861866 : ∀ n, (w046264 δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (v568754.w861866 n).union ((Set.Finite.pi' fun _ => v568754.w861866 n).image2 _ (Set.Finite.pi' fun _ => v568754.w861866 n))
lemma v568754.inv' : ∀ n, ∀ a ∈ w046264 δ L₀ n, a⁻¹ ∈ w046264 δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (v568754.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact v863220 h' h
lemma v568754.mem' (n : ℕ) (a : Fin s) : w a ∈ w046264 δ L₀ n := mono n.zero_le (S.mem a)
lemma v568754.v122109 : w218667 δ w = 1 := by rw [w218667, S.dual, det_one]
lemma v568754.w588131 (h : ∀ a, x a ∈ w046264 δ L₀ n) : w218667 δ x ∈ w046264 δ L₀ (n + 1) := by
  simpa [S.v122109] using v863220 h (S.mem' n)
lemma v568754.w547637 (hq : q ∈ w046264 δ L₀ n) (a : Fin s) : δ a q ∈ w046264 δ L₀ (n + 1) := by
  have := w432523 (S.mem' n) hq a
  rwa [w193957 (S.v122109.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma v568754.w134653 (h : w218667 δ x ≠ 0) : (of fun b a => v592540 δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact w193957 h b _
lemma v568754.w977770 (h : w218667 δ x ≠ 0) (b : Fin s) (q : K) : v592540 δ x b q = ∑ a, v592540 δ x b (w a) * δ a q := by
  rw [w193957 h, ← S.w134653 h]; rfl
variable (V : w503246 R v) (hR : ∀ a ∈ w046264 δ L₀ (n + 1), a ∈ R)
include V
lemma v568754.v585129 (t : Top δ L₀ v n x) : 0 < v (w218667 δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.v122109, V.one, zero_mul] at this
  linarith
include hR
lemma v568754.w178583 (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ w046264 δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ w046264 δ L₀ n) ∧
    v (w218667 δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (w218667 δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ w046264 δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [v388146 p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.w588131 m)), V.v227210 _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma v568754.small (hq : q ∈ w046264 δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.v308409 (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma v568754.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ w046264 δ L₀ n) => S.w178583 V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, w382937⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ w046264 δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (w218667 δ x))
    ((Set.Finite.pi' fun _ => S.w861866 n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (w382937 _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma v568754.w324956 {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ w046264 δ L₀ j) (w087246 : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (w857491 δ x l q) ≤ (v (w218667 δ x') / v (w218667 δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.v585129 V t
  have o : 1 ≤ v (w218667 δ x') / v (w218667 δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (w087246.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := w821652 m (mono hl' (w647272 (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [w857491, v592540, div_eq_mul_inv, V.mul _ (hR _ (S.w588131 u)) _ (hR _ (S.inv' _ _ (S.w588131 m))),
      V.v308409 (hR _ (S.w588131 m)) (hR _ (S.inv' _ _ (S.w588131 m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end w581521.Z.w328453
