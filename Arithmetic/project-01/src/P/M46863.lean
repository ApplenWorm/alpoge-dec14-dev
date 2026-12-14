module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

section w005000

variable {σ : Type*}

def w258201 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def w999295 (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ w258201 p ≤ B

theorem w319471 {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : w258201 p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold w258201
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem w864563 (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ w258201 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem w280111 : w258201 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w258201]

theorem w921024 (m : σ →₀ ℕ) (c : ℤ) :
    w258201 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w258201]
  · simp [w258201, support_monomial, hc]

theorem w785813 (p q : MvPolynomial σ ℤ) :
    w258201 (p + q) ≤ w258201 p + w258201 q := by
  classical
  rw [w319471 (s := p.support ∪ q.support) support_add,
    w319471 (s := p.support ∪ q.support) Finset.subset_union_left,
    w319471 (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem w691933 (p : MvPolynomial σ ℤ) : w258201 (-p) = w258201 p := by
  simp [w258201, support_neg]

theorem w019961 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w258201 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w258201 (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w785813 _ _).trans (Nat.add_le_add_left ih _)

theorem w307042 (p q : MvPolynomial σ ℤ) :
    w258201 (p * q) ≤ w258201 p * w258201 q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc w258201 (p * q)
      = w258201 ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          w258201 (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (w019961 _ _).trans (Finset.sum_le_sum fun i _ => w019961 _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [w921024, Int.natAbs_mul]
    _ = w258201 p * w258201 q := by rw [w258201, w258201, Finset.sum_mul_sum]

theorem w797177 [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end w005000

namespace w999295

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : w999295 D B p) (hD : D ≤ D') (hB : B ≤ B') : w999295 D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem w507271 (h : w999295 D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (w864563 p m).trans h.2

theorem v665726 (D B : ℕ) : w999295 D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem v122109 (D : ℕ) : w999295 D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, w921024]
  rfl

theorem v456241 (D : ℕ) (c : ℤ) : w999295 D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, w921024]

theorem X (i : σ) : w999295 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, w921024]
  rfl

theorem add (hp : w999295 D B p) (hq : w999295 D' B' q) :
    w999295 (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (w785813 _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem v480196 (hp : w999295 D B p) : w999295 D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [w691933]; exact hp.2⟩

theorem v121055 (hp : w999295 D B p) (hq : w999295 D' B' q) :
    w999295 (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.v480196

theorem mul (hp : w999295 D B p) (hq : w999295 D' B' q) :
    w999295 (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (w307042 _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : w999295 D B p) (n : ℕ) : w999295 (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using v122109 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem v078602 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, w999295 D B (f i)) : w999295 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v665726 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem v227210 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, w999295 D B (f i)) :
    w999295 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v122109 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, w999295 D B (M i j)) :
    w999295 (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have w220495 : ∀ s : Equiv.Perm n, w999295 (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (v456241 (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (v227210 Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := v078602 Finset.univ _ fun s _ => w220495 s
  simpa [Fintype.card_perm] using h2

theorem w378391 [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    w999295 D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc w258201 p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (w797177 p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end w999295

section w073423

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem w270170 (m : ι →₀ ℕ) : w986185 T m ≤ m.sum fun _ e => e := by
  unfold w986185 Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem w672961 (E : MvPolynomial ι ℤ) :
    w554088 T E ≤ E.totalDegree := by
  unfold w554088
  exact Finset.sup_le fun m hm => (w270170 T m).trans (le_totalDegree hm)

theorem w999295.w784842 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : w999295 D B E) (n : ι) (K : ℕ) :
    w999295 (D + K) B (w784842 T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold w439130.w611278.w784842
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - w986185 T m) = K - w986185 T m := rfl
    omega
  · unfold w439130.w611278.w784842
    refine (w019961 _ _).trans ?_
    simp only [w921024]
    exact h.2

theorem w999295.w506967 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : w999295 D B E) (n : ι) :
    w999295 (2 * D) B (w506967 T n E) := by
  have h1 := h.w784842 T n (w554088 T E)
  have h2 := w672961 T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end w073423

end w439130.w611278

