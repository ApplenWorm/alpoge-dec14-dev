module

public import P.M49933

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem w949677 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem w000300 {a b : Fin n → A} (h : w361913 (fun x => x) a = w361913 (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  exact ⟨_, Equiv.ofFiberEquiv_map fun l => Fintype.equivOfCardEq
    (by simpa [Fintype.card_subtype, w361913] using (congrFun h l).symm)⟩

omit [Fintype A] [Fintype B] in
theorem w727789 {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B}
    {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : w361913 c a l = w361913 c' b l' := by
  unfold w361913; congr 1; ext k; simp [h]

omit [Fintype A] in
theorem w373081 {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    w361913 c (fun k => a (σ k)) = w361913 c a := by
  funext l; unfold w361913; exact card_equiv σ (by simp)

theorem w391366 (a : Fin n → A) : ∑ l, w361913 (fun x => x) a l = n := by
  have := w508539 (fun x => x) a fun _ => (1 : ℝ)
  simp at this; exact_mod_cast this.symm

def w802733 (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ :=
  w361913 (fun x => x) (fun k => (r k, i k)) (a, b)

theorem w380601 (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * w802733 r i a b := by
  simpa [w802733, Fintype.sum_prod_type] using
    w508539 (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2

omit [Fintype A] [Fintype B] in
theorem w180699 {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    w802733 r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [w802733, w361913, filter_eq_empty_iff]

omit [Fintype A] in
theorem w014287 (r : Fin n → A) (i : Fin n → B) (a : A) :
    ∑ b, w802733 r i a b = w361913 (fun x => x) r a := by
  classical
  simp only [w802733, w361913]
  rw [card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  congr 1; ext k; simp

omit [Fintype B] in
theorem w018008 (r : Fin n → A) (i : Fin n → B) (b : B) :
    ∑ a, w802733 r i a b = w361913 (fun x => x) i b := by
  rw [← w014287 i r b]
  exact sum_congr rfl fun a _ => w727789 fun k => by simp [and_comm]

omit [Fintype A] in
theorem w474694 (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1)
    (r : Fin n → A) (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 :=
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def w426797 (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem w595031 (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : w426797 w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b -
      ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [w426797, mul_sub, mul_sum]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hm : (n : ℝ) * Real.negMulLog ((∑ b, π a b : ℕ) / n) =
      ∑ b, -Real.log ((∑ b, π a b : ℕ) / n) * π a b := by
    rw [← mul_sum, Real.negMulLog]; push_cast; field_simp
  rw [hm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases Nat.eq_zero_or_pos (π a b) with h | h
  · simp [h]
  have hm0 : ((∑ b, π a b : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))).ne'
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Real.negMulLog, Real.log_div hp hn', Real.log_div hm0 hn', Real.log_div hp hm0]
  field_simp; ring

theorem w763557 (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ)
    (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, w802733 r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (w426797 w n π) := by
  have key : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (w426797 w n π) *
      ∏ k, (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun i hi => by
    have hpos : ∀ k, 0 < (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun k => by
      have h0 : 0 < π (r k) (i k) := Nat.pos_of_ne_zero fun h =>
        w180699.1 ((congrFun₂ (hπ i hi) _ _).trans h) k rfl rfl
      exact div_pos (by exact_mod_cast h0)
        (by exact_mod_cast h0.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
    have hl : ∑ k, Real.log (w (r k) (i k)) = w426797 w n π +
        ∑ k, Real.log ((π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ)) := by
      rw [w595031 w hn, w380601 r i fun a b => Real.log (w a b),
        w380601 r i fun a b => Real.log ((π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)), hπ i hi]
      ring
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← Real.exp_sum, hl, Real.exp_add,
      Real.exp_sum]
    exact congrArg _ (prod_congr rfl fun k _ => Real.exp_log (hpos k))
  rw [sum_congr rfl key, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (w474694
    (fun a b => (π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)) (fun a b => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]; exact div_self_le_one _

theorem w459724 (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B))
    (hν : ∀ u ∈ W, w361913 (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [(Real.exp_pos _).le]
  have hs : ∑ b, ν b = n := by rw [← hν u hu]; exact w391366 u
  have := w763557 (fun (_ : Unit) (_ : B) => (1 : ℝ)) hn (fun _ => ()) (fun _ b => ν b) W
    (fun i hi => by
      ext ⟨⟩ b; rw [← congrFun (hν i hi) b]; simpa using w018008 (fun _ => ()) i b)
    fun _ _ _ => one_pos
  simpa [w426797, hs, hn.ne'] using this

theorem w585011 (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with w802733 r i' = w802733 r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨w802733 r i a b, w805823 ..⟩
  rw [← sum_fiberwise W cl f]
  refine (sum_le_sum fun c _ => (?_ : _ ≤ M)).trans ?_
  · by_cases he : ∃ i ∈ W, cl i = c
    · obtain ⟨i, w626046, rfl⟩ := he
      refine (sum_congr (filter_congr fun i' _ => ?_) fun _ _ => rfl).trans_le (h i w626046)
      exact ⟨fun e => funext₂ fun a b => congrArg Fin.val (congrFun₂ e a b),
        fun e => funext₂ fun a b => Fin.ext (congrFun₂ e a b)⟩
    · exact (sum_eq_zero fun i hi => (he ⟨i, mem_filter.1 hi⟩).elim).trans_le hM
  · simp [Fintype.card_fun, ← pow_mul, mul_comm]

end w357961.v174784.w693706
