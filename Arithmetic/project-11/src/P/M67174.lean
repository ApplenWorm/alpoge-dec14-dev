import P.M76233

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial

section w619721
variable (S : Type) [CommRing S]

private def w619721 : w548559.w560912 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem w574209 {x : ℤ} {a : S} : a ∈ (w619721 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem w339088 : Monotone (w619721 S).F := fun _ _ h _ ha =>
  w574209.2 ((w574209.1 ha).imp_left h.trans')

private theorem w499176 {p m : ℕ} (a : WittVector p S) : w548559.w265716 (w619721 S) 0 m a :=
  fun _ _ => w574209.2 (Or.inl (by simp))

end w619721

section w993968
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : w548559.w560912 R} {m : ℕ}

private theorem w693423 (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, w548559.w265716 F (γ v) m (z v)) (d : σ →₀ ℕ) :
    w548559.w265716 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (w548559.w265716.v122109 : w548559.w265716 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem w267478 {z z' : WittVector p R} {γ δ : ℤ} (hz : w548559.w265716 F γ m z)
    (hz' : w548559.w265716 F γ m z') (hd : w548559.w265716 F (δ + γ) m (z - z')) (k : ℕ) :
    w548559.w265716 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (w548559.w265716.v665726 : w548559.w265716 F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((w548559.w265716.v078602 (γ := k * γ) fun i hi => ?_).mul hd).v712382 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).v712382 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem w739643 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, w548559.w265716 F (γ v) m (z v)) (hz' : ∀ v, w548559.w265716 F (γ v) m (z' v))
    (hd : ∀ v, w548559.w265716 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    w548559.w265716 F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (w548559.w265716.v665726 : w548559.w265716 F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).v712382 (by ring)).add
      (((w267478 (hz v) (hz' v) (hd v) k).mul (w693423 z' γ hz' b)).v712382 (by ring))

end w993968

section weights

private theorem w019111 {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : v174850 fun _ : κ => m + 1) :
    v957260 p 1 J * (p : ℝ) ^ m = Finsupp.weight (w724118 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← w615456 (m + 1) J]
  ring

private theorem w934666 {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem w009781 {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev w883223 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 S) (k : ℤ) :
    w548559.w560912 (v129527 S dep) :=
  w739323 Φ (k • Finsupp.weight (w724118 p))

private theorem w319913 {σ : Type} {Φ : w548559.w560912 S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : w548559.w265716 Φ γ m a) :
    w548559.w265716 (w739323 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact w890533 w (ha j hj)

private theorem w295339 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 S) (k : ℤ) (m : ℕ) (l : ι) :
    w548559.w265716 (w883223 p Φ k) (-k) m (w317477 p dep S l) :=
  w753978 _ l m fun v _ => w300543 v (by simp [Finsupp.weight_single, w724118])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem w904668 {Φ : w548559.w560912 S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, w548559.w265716 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : w300491 p ν (v129527 S fun _ : κ => m + 1)}
    (hc : ∀ i, w548559.w265716 (w883223 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, w548559.w265716 (w883223 p (w619721 S) 1) (-1) m (η i)) (i : ν) :
    w548559.w265716 (w883223 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)) ∧
      w548559.w265716 (w883223 p (w619721 S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [w009781 (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine w548559.w265716.v078602 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : w548559.w265716 (w883223 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (w317477 p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact w295339 Φ _ m l
    refine ((w319913 _ (hN i d)).mul (w693423 _ _ hz d)).mono (w405972 hΦ _) ?_
    rw [w934666]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : w548559.w265716 (w883223 p (w619721 S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (w317477 p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact w295339 (w619721 S) 1 m l
    refine ((w319913 _ (w499176 ((N i).coeff d))).mul (w693423 _ _ hz d)).mono
      (w405972 w339088 _) ?_
    rw [w934666]
    linarith [(key d hd).2]

private theorem w924625
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : w300491 p ν (v129527 S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, w548559.w265716 (w883223 p (w619721 S) 1) (-1) m (η i))
    (w018422 : ∀ i, w548559.w265716 (w883223 p (w619721 S) 1) (-1) m (η' i))
    (hd : ∀ i, w548559.w265716 (w883223 p (w619721 S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    w548559.w265716 (w883223 p (w619721 S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (w317477 p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine w548559.w265716.v078602 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (w317477 p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (w317477 p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v w573381 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp w573381)
      · rfl
    rw [he, sub_self, mul_zero]
    exact w548559.w265716.v665726
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : w300491 p ν (v129527 S fun _ : κ => m + 1))
      (hζ : ∀ i, w548559.w265716 (w883223 p (w619721 S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      w548559.w265716 (w883223 p (w619721 S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (w317477 p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact w295339 (w619721 S) 1 m l
  have w672845 (v : ν ⊕ κ) : w548559.w265716 (w883223 p (w619721 S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (w317477 p _ S) v - Sum.elim η' (w317477 p _ S) v) := by
    rcases v with l | l
    · exact (hd l).v712382 (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact w548559.w265716.v665726
  refine ((w319913 _ (w499176 ((N i).coeff d))).mul (w739643 _ _
      _ _ (hz η hη) (hz η' w018422) w672845 d)).mono (w405972 w339088 _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := w009781 (f := fun l => d (.inl l)) hl
  rw [w934666]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [w009781 (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem w376598 : w272232 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, w458178, hη⟩ : ∃ η : ℕ → w300491 p ν (v129527 S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (w317477 p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      w548559.w265716 (w883223 p Φ (2 * c)) (-c) m (η r i) ∧
        w548559.w265716 (w883223 p (w619721 S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [w458178] using ⟨w548559.w265716.v665726, w548559.w265716.v665726⟩
    | succ r ih =>
      rw [hη]
      exact w904668 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      w548559.w265716 (w883223 p (w619721 S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [w458178] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (w924625 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).v712382
        (by push_cast; ring)
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [w360719, mem_restrictSupport_iff]
    intro J w513829
    rcases w574209.1 (w024321.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ w527694, w019111]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (w724118 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp w513829)
  · refine hΦ ?_ (w024321.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, w341557]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (w317477 p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, w360719, mem_restrictSupport_iff]
    intro J w513829
    rcases w574209.1 (w024321.1 ((diff (t * p ^ m) i).v480196 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right w527694, w019111]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (w724118 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp w513829)

end w403962.w957938
