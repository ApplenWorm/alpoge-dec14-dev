import P.M10357

section

noncomputable section
namespace w439130.V.v621234
open w357961.w560388.w846893 MvPolynomial

section w109966
variable {σ S : Type} [CommRing S]

def w739323 (Φ : w548559.w560912 S) (w : (σ →₀ ℕ) →+ ℤ) : w548559.w560912 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem w024321 {Φ : w548559.w560912 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (w739323 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem w405972 {Φ : w548559.w560912 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (w739323 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((w024321.1 hP) J)

variable (S) in
def w619721 : w548559.w560912 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem w574209 {x : ℤ} {a : S} : a ∈ (w619721 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem w339088 : Monotone (w619721 S).F := fun x y h a ha => by
  rw [w574209] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end w109966

section w993968
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : w548559.w560912 R} {m : ℕ}

theorem w693423 (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, w548559.w265716 F (γ v) m (z v))
    (d : σ →₀ ℕ) : w548559.w265716 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (w548559.w265716.v122109 : w548559.w265716 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem w267478 {z z' : WittVector p R} {γ δ : ℤ} (hz : w548559.w265716 F γ m z)
    (hz' : w548559.w265716 F γ m z') (hd : w548559.w265716 F (δ + γ) m (z - z')) (k : ℕ) :
    w548559.w265716 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact w548559.w265716.v665726
  rw [← geom_sum₂_mul]
  refine ((w548559.w265716.v078602 (γ := k * γ) fun i hi => ?_).mul hd).v712382 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).v712382 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem w739643 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, w548559.w265716 F (γ v) m (z v)) (hz' : ∀ v, w548559.w265716 F (γ v) m (z' v))
    (hd : ∀ v, w548559.w265716 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    w548559.w265716 F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact w548559.w265716.v665726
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
variable {κ : Type} {dep : κ → ℕ}

def w724118 (p : ℕ) (dep : κ → ℕ) : v174850 dep →+ ℤ :=
  Finsupp.weight fun v : v973332 dep => (p : ℤ) ^ v.1.2

theorem w537448 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : v174850 dep) :
    w724118 p dep J = ∑ l, (w731930 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w731930, map_add, Nat.cast_add]
  | single v k =>
    rw [w724118, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [w731930, Finsupp.weight_single]
    · intro l _ hl
      simp [w731930, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem w868523 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : v174850 fun _ : κ => m + 1) : v957260 p 1 J = (w724118 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w723958, w537448]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem w934666 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w319913 {σ : Type} (Φ : w548559.w560912 S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : w548559.w265716 Φ γ m a) :
    w548559.w265716 (w739323 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, w024321]
  intro J
  rw [coeff_C]
  split_ifs with w513829
  · subst w513829; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem w499176 {m : ℕ} (a : WittVector p S) : w548559.w265716 (w619721 S) 0 m a := fun j _ => by
  rw [w574209]; left; simp

omit [Fact p.Prime] in
theorem w300543 {σ : Type} {Φ : w548559.w560912 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (w739323 Φ w).F x := by
  classical
  rw [w024321]
  intro J
  rw [coeff_X]
  split_ifs with w513829
  · subst w513829; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem w907937 {κ : Type} {dep : κ → ℕ} (Φ : w548559.w560912 S) (k : ℤ) (v : v973332 dep) :
    (X v : v129527 S dep) ∈ (w739323 Φ (k • w724118 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  w300543 v (by simp [w724118, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem w295339 {κ : Type} {dep : κ → ℕ} (Φ : w548559.w560912 S) (k : ℤ) (m : ℕ) (l : κ) :
    w548559.w265716 (w739323 Φ (k • w724118 p dep)) (-k) m (w317477 p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : v973332 dep) : MvPolynomial (v973332 dep) S) else 0) ∈
    (w739323 Φ (k • w724118 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact w907937 Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section w946426
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem w578946 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem w526613 {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end w946426

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def w169431 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : w300491 p ν (v129527 S fun _ : κ => m + 1)) (i : ν) : WittVector p (v129527 S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)

theorem w709213 [Fintype ν] [Fintype κ] {Φ : w548559.w560912 S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, w548559.w265716 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : w300491 p ν (v129527 S fun _ : κ => m + 1)}
    (hΨ : ∀ i, w548559.w265716 (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    w548559.w265716 (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m
        (w169431 m N η i) ∧
      w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m
          (w169431 m N η i) := by
  rw [w169431, eval₂_eq]
  constructor
  · have hz : ∀ v, w548559.w265716 (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (w317477 p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact w295339 Φ (2 * c) m l
    refine w548559.w265716.v078602 fun d hd => ?_
    refine ((w319913 Φ _ (hN i d)).mul (w693423 _ _ hz d)).mono (w405972 hΦ _) ?_
    rw [w934666]
    have h2 := (w578946 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (w317477 p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using w295339 (w619721 S) 1 m l
    refine w548559.w265716.v078602 fun d hd => ?_
    refine ((w319913 (w619721 S) _ (w499176 (m := m) ((N i).coeff d))).mul
      (w693423 _ _ hz d)).mono (w405972 w339088 _) ?_
    rw [w934666]
    have h1 := (w578946 (hsupp i d hd)).2
    linarith

theorem w548087 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : w300491 p ν (v129527 S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η i))
    (w018422 : ∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (w169431 m N η i - w169431 m N η' i) := by
  rw [w169431, w169431, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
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
  · push Not at hA
    have hz : ∀ ζ : w300491 p ν (v129527 S fun _ : κ => m + 1),
        (∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (w317477 p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using w295339 (w619721 S) 1 m l
    have w672845 : ∀ v, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (w317477 p _ S) v - Sum.elim η' (w317477 p _ S) v) := by
      rintro (l | l)
      · exact (hd l).v712382 (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact w548559.w265716.v665726
    refine ((w319913 (w619721 S) _ (w499176 (m := m) ((N i).coeff d))).mul
      (w739643 _ _ _ _ (hz η hη) (hz η' w018422) w672845 d)).mono (w405972 w339088 _) ?_
    rw [w934666]
    have h2 := w526613 (hsupp i d hd') hA
    linarith

end iteration

theorem v572614 : v519249 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (w169431 m N)^[n + 1] 0 = w169431 m N ((w169431 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      w548559.w265716 (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m
        ((w169431 m N)^[r] 0 i) ∧
      w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m
        ((w169431 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨w548559.w265716.v665726, w548559.w265716.v665726⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact w709213 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, w548559.w265716 (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((w169431 m N)^[r + 1] 0 i - (w169431 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := w548087 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.v712382 (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(w169431 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := w024321.1 ((good (t * p ^ m) i).2 j hj)
    rw [w360719, mem_restrictSupport_iff]
    intro J w513829
    rcases w574209.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ v957260 p 1 J
      rw [w868523, div_le_div_iff_of_pos_right w527694]
      have h1 : (p : ℤ) ^ j ≤ w724118 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp w513829)
  · intro J
    refine hΦ ?_ (w024321.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, w537448]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((w169431 m N)^[t * p ^ m] 0)
        (w317477 p (fun _ : κ => m + 1) S)) (N i) = (w169431 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := w024321.1 ((diff (t * p ^ m) i).v480196 j hj)
    rw [w360719, mem_restrictSupport_iff]
    intro J w513829
    rcases w574209.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ v957260 p 1 J
      rw [w868523, le_div_iff₀ w527694]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ w724118 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp w513829)

end w439130.V.v621234
