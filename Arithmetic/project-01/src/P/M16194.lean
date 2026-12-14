module
public import P.M38986
public import P.M11308
public import P.M25033
public import P.M50379

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex

variable {g : ℕ}

private def w570514 (N : ℕ) (m : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (m j : ℂ) * z j) / N)

private def w935909 (N : ℕ) (f : (Fin g → ℂ) → ℂ) (a : (Fin g → ℤ) → ℂ) : Prop :=
  ∀ z, Summable (fun m => ‖a m * w570514 N m z‖) ∧
    HasSum (fun m => a m * w570514 N m z) (f z)

private lemma w751058 (N : ℕ) (m m' : Fin g → ℤ) (z : Fin g → ℂ) :
    w570514 N (m + m') z = w570514 N m z * w570514 N m' z := by
  rw [w570514, w570514, w570514, ← exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma w899975 (N : ℕ) (m : Fin g → ℤ) (z w : Fin g → ℂ) :
    w570514 N m (z + w) = w570514 N m z * w570514 N m w := by
  rw [w570514, w570514, w570514, ← exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma w598302 (N : ℕ) (z : Fin g → ℂ) : w570514 N 0 z = 1 := by
  simp [w570514]

private lemma w338169 (N : ℕ) (m : Fin g → ℤ) : w570514 N m 0 = 1 := by
  simp [w570514]

private lemma w025769 (N : ℕ) (s : Fin g → ℤ) (z : Fin g → ℂ) :
    w570514 N (-s) z * w570514 N s z = 1 := by
  rw [← w751058, neg_add_cancel, w598302]

private lemma w935909.v633342 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a b : (Fin g → ℤ) → ℂ} (ha : w935909 N f a) (hb : w935909 N f b) : a = b := by
  have hsum : Summable fun m => ‖(a - b) m‖ := by
    refine ((ha 0).1.add (hb 0).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    simp only [w338169, mul_one, Pi.sub_apply]
    exact norm_sub_le _ _
  have w307406 : ∀ t : Fin g → ℝ, HasSum (fun m => (a - b) m *
      exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hz : ∀ m, w570514 N m (fun j => (N : ℂ) * t j) =
        exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ)) := by
      intro m
      rw [w570514]
      congr 1
      push_cast
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h := (ha fun j => (N : ℂ) * t j).2.sub (hb fun j => (N : ℂ) * t j).2
    rw [sub_self] at h
    convert h using 1
    funext m
    rw [Pi.sub_apply, hz, sub_mul]
  exact sub_eq_zero.mp (w342018 (Fin g) (a - b) hsum w307406)

private lemma w490257 (N : ℕ) : w935909 N (g := g) (fun _ => 0) 0 := by
  intro z
  simp only [Pi.zero_apply, zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

private lemma w367972 (N : ℕ) :
    w935909 N (g := g) (fun _ => 1) (Pi.single 0 1) := by
  intro z
  have h0 : ∀ m, m ≠ 0 → (Pi.single 0 1 : (Fin g → ℤ) → ℂ) m * w570514 N m z = 0 :=
    fun m hm => by simp [hm]
  refine ⟨(hasSum_single (0 : Fin g → ℤ) fun m hm => by rw [h0 m hm, norm_zero]).summable, ?_⟩
  convert hasSum_single (0 : Fin g → ℤ) h0 using 1
  simp [w598302]

private lemma w935909.add {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : w935909 N f a) (hb : w935909 N h b) :
    w935909 N (fun z => f z + h z) (a + b) := by
  intro z
  refine ⟨((ha z).1.add (hb z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · convert (ha z).2.add (hb z).2 using 1
    funext m
    rw [Pi.add_apply, add_mul]

private lemma w935909.v305283 {N : ℕ} {f : (Fin g → ℂ) → ℂ} {a : (Fin g → ℤ) → ℂ}
    (ha : w935909 N f a) (c : ℂ) : w935909 N (fun z => c * f z) (c • a) := by
  intro z
  refine ⟨((ha z).1.mul_left ‖c‖).congr fun m => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  · convert (ha z).2.mul_left c using 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma w935909.mul {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : w935909 N f a) (hb : w935909 N h b) :
    w935909 N (fun z => f z * h z) (fun m => ∑' p, a p * b (m - p)) := by
  intro z
  set u : (Fin g → ℤ) → ℂ := fun p => a p * w570514 N p z
  set v : (Fin g → ℤ) → ℂ := fun q => b q * w570514 N q z
  have hu : Summable fun p => ‖u p‖ := (ha z).1
  have w573381 : Summable fun q => ‖v q‖ := (hb z).1
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun y => (y.1 + y.2, y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun x => u x.2 * v (x.1 - x.2)
  have w826622 : F = (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) ∘ e := rfl
  have hFn : Summable fun x => ‖F x‖ := by
    have := (e.summable_iff (f := fun y : (Fin g → ℤ) × (Fin g → ℤ) => ‖u y.1 * v y.2‖)).mpr
      (Summable.mul_norm hu w573381)
    exact this
  have hG : HasSum (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) (f z * h z) := by
    rw [← (ha z).2.tsum_eq, ← (hb z).2.tsum_eq, tsum_mul_tsum_of_summable_norm hu w573381]
    exact (summable_mul_of_summable_norm hu w573381).hasSum
  have hF : HasSum F (f z * h z) := by
    rw [w826622]
    exact (e.hasSum_iff).mpr hG
  have w220495 : ∀ m, (∑' p, a p * b (m - p)) * w570514 N m z = ∑' p, F (m, p) := by
    intro m
    rw [← tsum_mul_right]
    congr 1
    funext p
    have hm : w570514 N m z = w570514 N p z * w570514 N (m - p) z := by
      rw [← w751058, add_sub_cancel]
    simp only [F, u, v, hm]
    ring
  refine ⟨?_, hF.prod_fiberwise fun m => ?_⟩
  · refine hFn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [w220495]
    exact norm_tsum_le_tsum_norm (hFn.prod_factor m)
  · rw [w220495]
    exact (hFn.of_norm.prod_factor m).hasSum

private lemma w490316 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, w935909 N (F i) a) :
    ∃ a, w935909 N (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using w490257 N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, ?_⟩
    simpa only [Finset.sum_insert hi] using ha.add hb

private lemma w641224 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, w935909 N (F i) a) :
    ∃ a, w935909 N (fun z => ∏ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using w367972 N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact ⟨_, by simpa only [Finset.prod_insert hi] using ha.mul hb⟩

private lemma w056343 {N : ℕ} {f : (Fin g → ℂ) → ℂ}
    (hf : ∃ a, w935909 N f a) (n : ℕ) : ∃ a, w935909 N (fun z => f z ^ n) a := by
  induction n with
  | zero => exact ⟨_, by simpa using w367972 N⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, by simpa only [pow_succ] using ha.mul hb⟩

private lemma w874683 {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (c : w935068 g N) :
    ∃ a, w935909 N (fun z => w304546 N τ z c) a := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ι : (Fin g → ℤ) → (Fin g → ℤ) := fun n j => (N : ℤ) * n j + ((c.1 j : ℕ) : ℤ) with hι
  have hinj : Function.Injective ι := by
    intro n n' h
    funext j
    have h1 := congrFun h j
    simp only [ι, add_left_inj] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) h1
  set u : (Fin g → ℤ) → Fin g → ℂ := fun n j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N with hu
  set t : (Fin g → ℤ) → ℂ := fun n => exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
    2 * Real.pi * I * (u n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / N)) with ht
  have w220495 : ∀ z n, t n * w570514 N (ι n) z =
      exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
        2 * Real.pi * I * (u n ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N)) := by
    intro z n
    have key : (∑ j, ((ι n j : ℤ) : ℂ) * z j) / N = ∑ j, u n j * z j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ι, u]
      push_cast
      field_simp
    rw [ht, w570514, ← exp_add, mul_div_assoc, key]
    congr 1
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∀ z, Summable fun n => ‖t n * w570514 N (ι n) z‖ := by
    intro z
    refine (w153136 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / N)
      (fun j => z j + ((c.2 j : ℕ) : ℂ) / N)).congr fun n => ?_
    rw [w220495]
    simp only [w223043, Multiset.map_zero, Multiset.prod_zero, one_mul, w745677,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, u]
  have hθ : ∀ z, HasSum (fun n => t n * w570514 N (ι n) z) (w304546 N τ z c) := by
    intro z
    convert (hsum z).of_norm.hasSum using 1
    simp only [w304546, w220495, u]
  refine ⟨Function.extend ι t 0, fun z => ?_⟩
  have w855606 : (fun m => Function.extend ι t 0 m * w570514 N m z) =
      Function.extend ι (fun n => t n * w570514 N (ι n) z) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  have w271415 : (fun m => ‖Function.extend ι t 0 m * w570514 N m z‖) =
      Function.extend ι (fun n => ‖t n * w570514 N (ι n) z‖) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  exact ⟨w271415 ▸ (summable_extend_zero hinj).mpr (hsum z),
    w855606 ▸ (hasSum_extend_zero hinj).mpr (hθ z)⟩

private lemma w750593 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (G : MvPolynomial (w935068 g N) ℂ) :
    ∃ a, w935909 N (fun z => eval (w352600 N τ z) G) a := by
  have w990265 : (fun z => eval (w352600 N τ z) G) =
      fun z => ∑ d ∈ G.support, G.coeff d * ∏ c, w304546 N τ z c ^ d c := by
    funext z
    rw [eval_eq']
    rfl
  rw [w990265]
  refine w490316 _ _ fun d _ => ?_
  obtain ⟨a, ha⟩ := w641224 Finset.univ
    (fun c z => w304546 N τ z c ^ d c)
    fun c _ => w056343 (w874683 hN hτ c) (d c)
  exact ⟨_, ha.v305283 (G.coeff d)⟩

private lemma w310208 {σ : Type*} [Finite σ] {G : MvPolynomial σ ℂ}
    {k : ℕ} (hG : G.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) G = c ^ k * eval x G := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w708282 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) (c : w935068 g N) :
    w304546 N τ (z + w778996 τ (fun j => (N : ℤ) * p j) 0) c =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) *
        w304546 N τ z c := by
  rw [w925158 g N τ z _ 0 c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ∑ j, ((N : ℂ) * (p j : ℂ)) * (((c.2 j : ℕ) : ℂ) / N) =
      ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => by field_simp
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    mul_add, Finset.sum_add_distrib]
  push_cast
  rw [h1]
  ring

private def w035846 (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ) : ℂ :=
  exp (-(k : ℂ) * (Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
    τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))))

private lemma w802516 {N k : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {G : MvPolynomial (w935068 g N) ℂ} (hG : G.IsHomogeneous k)
    (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval (w352600 N τ (z + w778996 τ (fun j => (N : ℤ) * p j) 0)) G =
      w035846 N k τ p * w570514 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
        eval (w352600 N τ z) G := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have w619250 : w352600 N τ (z + w778996 τ (fun j => (N : ℤ) * p j) 0) =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) •
        w352600 N τ z := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    exact w708282 hN hτ p z c
  rw [w619250, w310208 hG, ← exp_nat_mul, w035846, w570514, ← exp_add]
  congr 2
  have h1 : ∑ j, ((-(((k * N ^ 2 : ℕ) : ℤ) * p j) : ℤ) : ℂ) * z j =
      -((k : ℂ) * N ^ 2) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : ∑ j, (((N : ℤ) * p j : ℤ) : ℂ) * z j = (N : ℂ) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Pi.neg_apply, dotProduct] at *
  rw [h1, h2]
  field_simp
  ring

private lemma w935909.w307439 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : w935909 N f a) (w : Fin g → ℂ) (c : ℂ)
    (s : Fin g → ℤ) (hf : ∀ z, f (z + w) = c * w570514 N (-s) z * f z) (m : Fin g → ℤ) :
    a m * w570514 N m w = c * a (m + s) := by
  have h1 : w935909 N (fun z => f (z + w)) (fun m => a m * w570514 N m w) := by
    intro z
    have e : ∀ m, a m * w570514 N m w * w570514 N m z =
        a m * w570514 N m (z + w) := fun m => by
      rw [w899975]
      ring
    simp only [e]
    exact ha (z + w)
  have h2 : w935909 N (fun z => f (z + w)) (fun m => c * a (m + s)) := by
    intro z
    have e : ∀ m, c * a (m + s) * w570514 N m z =
        c * w570514 N (-s) z * (a (m + s) * w570514 N (m + s) z) := fun m => by
      rw [w751058]
      linear_combination (-(c * a (m + s) * w570514 N m z)) * w025769 N s z
    simp only [e]
    constructor
    · have := ((Equiv.addRight s).summable_iff
        (f := fun m => ‖a m * w570514 N m z‖)).mpr (ha z).1
      exact (this.mul_left ‖c * w570514 N (-s) z‖).congr fun m => by simp
    · rw [hf z]
      exact (((Equiv.addRight s).hasSum_iff
        (f := fun m => a m * w570514 N m z)).mpr (ha z).2).mul_left _
  exact congrFun (h1.v633342 hN h2) m

private lemma w137206 {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (w352600 N τ z) G}) :
    ∃ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (w352600 N τ z) G := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by funext z; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hy
    exact ⟨G + H, hG.add hH, by funext z; simp⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by funext z; simp⟩

private lemma w895236 {K : ℕ} (hK : 0 < K) (m : Fin g → ℤ) :
    ∃ (r : Fin g → Fin K) (p : Fin g → ℤ),
      m = (fun j => ((r j : ℕ) : ℤ)) + fun j => (K : ℤ) * p j := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  refine ⟨fun j => ⟨(m j % K).toNat, ?_⟩, fun j => m j / K, ?_⟩
  · have h1 := Int.emod_nonneg (m j) hK'.ne'
    have h2 := Int.emod_lt_of_pos (m j) hK'
    omega
  · funext j
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact (Int.emod_add_mul_ediv (m j) K).symm

private def w179055 (N : ℕ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℤ) → ℂ := by
  classical
  exact if h : ∃ a, w935909 N f a then h.choose else 0

private lemma w476487 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : w935909 N f a) : w179055 N f = a := by
  have h : ∃ a, w935909 N f a := ⟨a, ha⟩
  simp only [w179055, h, ↓reduceDIte]
  exact h.choose_spec.v633342 hN ha

theorem w339409 : w963707 := by
  classical
  intro g N k τ hN hk hτ
  have w595136 : N ≠ 0 := hN.ne'
  have hK : 0 < k * N ^ 2 := by positivity
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (w352600 N τ z) G} with hV
  have w354342 : ∀ f ∈ V, w935909 N f (w179055 N f) := by
    intro f hf
    obtain ⟨G, -, rfl⟩ := w137206 hf
    obtain ⟨a, ha⟩ := w750593 w595136 hτ G
    rwa [w476487 w595136 ha]
  let Φ : V →ₗ[ℂ] (Fin g → Fin (k * N ^ 2)) → ℂ :=
    { toFun := fun f r => w179055 N f (fun j => ((r j : ℕ) : ℤ))
      map_add' := fun f h => by
        funext r
        have := w476487 w595136 ((w354342 f f.2).add (w354342 h h.2))
        change w179055 N
          (fun z => (f : (Fin g → ℂ) → ℂ) z + (h : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl
      map_smul' := fun c f => by
        funext r
        have := w476487 w595136 ((w354342 f f.2).v305283 c)
        change w179055 N (fun z => c * (f : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f w029106
    obtain ⟨G, hG, hfG⟩ := w137206 f.2
    have ha := w354342 f f.2
    have hres : ∀ r : Fin g → Fin (k * N ^ 2),
        w179055 N (f : (Fin g → ℂ) → ℂ) (fun j => ((r j : ℕ) : ℤ)) = 0 :=
      fun r => congrFun w029106 r
    have hqp : ∀ (p : Fin g → ℤ) (z : Fin g → ℂ),
        (f : (Fin g → ℂ) → ℂ) (z + w778996 τ (fun j => (N : ℤ) * p j) 0) =
          w035846 N k τ p * w570514 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
            (f : (Fin g → ℂ) → ℂ) z := by
      intro p z
      rw [hfG]
      exact w802516 w595136 hτ.1 hG p z
    have w579418 : ∀ m, w179055 N (f : (Fin g → ℂ) → ℂ) m = 0 := by
      intro m
      obtain ⟨r, p, rfl⟩ := w895236 hK m
      have h1 := ha.w307439 w595136 _ _ _ (hqp p) (fun j => ((r j : ℕ) : ℤ))
      rw [hres r, zero_mul] at h1
      have hF : w035846 N k τ p ≠ 0 := exp_ne_zero _
      exact (mul_eq_zero.mp h1.symm).resolve_left hF
    apply Subtype.ext
    funext z
    have h := (ha z).2
    simp only [w579418, zero_mul] at h
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact h.unique hasSum_zero
  calc Module.finrank ℂ V ≤ Module.finrank ℂ ((Fin g → Fin (k * N ^ 2)) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (k * N ^ 2) ^ g := by simp [Module.finrank_fintype_fun_eq_card]

end w439130.w611278
