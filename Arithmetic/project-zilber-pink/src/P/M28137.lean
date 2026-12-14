module
public import P.M44118
public import Q.M54411

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem v544855 : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem w221478 (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  simp [v957260, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem w097386 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := by
  simp [v957260]
omit [Fact p.Prime] in
private theorem w975539 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp [v957260, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem w406083 (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  simp [w975539, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem w279171 [DecidableEq ι] (l : ι) : w731930 p (0 : v174850 dep) l = 0 := by
  simp [w731930]
omit [Fact p.Prime] in
private theorem w466836 [DecidableEq ι] (a b : v174850 dep) (l : ι) : w731930 p (a + b) l = w731930 p a l + w731930 p
    b l := by
  simp [w731930]
omit [Fact p.Prime] in
private theorem w122871 [DecidableEq ι] (v : v973332 dep) (k : ℕ) (l : ι) :
    w731930 p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [w731930, Finsupp.weight_single, smul_ite]
theorem w267481 (v : v973332 dep) : 0 < w269440 p v := by
  exact div_pos (pow_pos v544855 _) (pow_pos v544855 _)
theorem w300495 (v : v973332 dep) : w269440 p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos v544855 _).le
theorem w763942 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b := by
  simp [v957260]
theorem w073840 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : v174850 dep) : 0 ≤ v957260 p ω a := by
  rw [w975539]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (w267481 v).le)
theorem w946431 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : v174850 dep) : v957260 p ω a ≤ v957260 p ω' a := by
  simp only [w975539]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (w267481 v).le) (Nat.cast_nonneg _)
private theorem w875861 {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : v174850 dep) :
    Finsupp.weight (fun v : v973332 dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (w731930 p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [w279171]
  | add a b ha hb => simp [w466836, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [w122871, Finsupp.weight_single] <;> ring
theorem w723958 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ l, ω l * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [v957260, show (fun v : v973332 dep => ω v.1.1 * w269440 p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [w269440, pow_succ]; ring, w875861 (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem w563870 [Finite ι] (γ : ℝ) : {a : v174850 dep | v957260 p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / w269440 p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * w269440 p v ≤ v957260 p 1 a := by
    simp only [v957260, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (w267481 u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (w267481 v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : v129527 K dep}

theorem w606670 : Q ∈ w271546 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a ≤ γ := Iff.rfl
theorem w516864 : Q ∈ w240864 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a < γ := Iff.rfl
theorem w910113 : Q ∈ w360719 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ v957260 p ω a := Iff.rfl
theorem w230301 : Q ∈ w518310 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < v957260 p ω a := Iff.rfl
theorem w423200 : Q ∈ w548977 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a = γ := Iff.rfl
theorem w367133 {a : v174850 dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem w294710 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w271546 p dep K ω γ') : Q * R ∈ w271546 p dep K ω (γ +
    γ') := by
  refine w606670.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [w763942]; linarith [w606670.1 h b hb, w606670.1 h' c hc]
theorem w888703 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w240864 p dep K ω γ') : Q * R ∈ w240864 p dep K ω
    (γ + γ') := by
  refine w516864.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [w763942]; linarith [w606670.1 h b hb, w516864.1 h' c hc]
theorem w262550 (h : Q ∈ w360719 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w360719 p dep K ω (γ +
    γ') := by
  refine w910113.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [w763942]; linarith [w910113.1 h b hb, w910113.1 h' c hc]
theorem w545178 (h : Q ∈ w518310 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w518310 p dep K ω
    (γ + γ') := by
  refine w230301.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [w763942]; linarith [w230301.1 h b hb, w910113.1 h' c hc]
theorem w256183 (h : Q ∈ w548977 p dep K ω γ) (h' : R ∈ w548977 p dep K ω γ') : Q * R ∈ w548977 p dep K ω (γ +
    γ') := by
  refine w423200.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [w763942]; linarith [w423200.1 h b hb, w423200.1 h' c hc]
omit [Fact p.Prime] in
private theorem w094232 {a : v174850 dep} (ha : a ∈ (1 : v129527 K dep).support) : v957260 p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ w097386 ω, absurd rfl ha]
theorem w539713 (h : Q ∈ w271546 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w271546 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w606670.2 fun a ha => (w094232 ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact w294710 ih h
theorem w034142 (h : Q ∈ w360719 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w360719 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w910113.2 fun a ha => (w094232 ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact w262550 ih h
theorem w595802 (h : Q ∈ w548977 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w548977 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w423200.2 fun a ha => w094232 ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact w256183 ih h
variable [Fintype ι] [DecidableEq ι]

private theorem w834211 {I a : v174850 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b - v957260 p ω I := by
  obtain ⟨b, hb, e⟩ := w166669 ha
  refine ⟨b, hb, ?_⟩
  simp only [w723958, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem w089147 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} {a : v174850 dep} (ha : a ∈ (v159054 dep K y
    Q).support) :
    ∃ b ∈ Q.support, v957260 p ω a ≤ v957260 p ω b := by
  obtain ⟨b, hb, h, -⟩ := w663388 ha
  refine ⟨b, hb, ?_⟩
  simp only [w723958]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem w606490 {y : w300491 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : v174850 dep}
    (ha : a ∈ (v159054 dep K y Q).support) : ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b := by
  obtain ⟨b, hb, -, e⟩ := w663388 ha
  refine ⟨b, hb, ?_⟩
  simp only [w723958]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem w780248 (I : v174850 dep) (h : Q ∈ w271546 p dep K ω γ) : D p K I Q ∈ w271546 p dep K ω (γ - v957260 p ω I)
    := by
  refine w606670.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  rw [e]; linarith [w606670.1 h b hb]
theorem w168005 (I : v174850 dep) (h : Q ∈ w548977 p dep K ω γ) : D p K I Q ∈ w548977 p dep K ω (γ - v957260 p ω I)
    := by
  refine w423200.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  rw [e]; linarith [w423200.1 h b hb]
theorem w987774 (hω : ∀ l, 0 ≤ ω l) (y : w300491 p ι K) (h : Q ∈ w240864 p dep K ω γ) : v159054 dep K y Q ∈ w240864 p
    dep K ω γ := by
  refine w516864.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w089147 hω ha
  linarith [w516864.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem w391810 {y : w300491 p ι K} : Q ∈ w084218 dep K y ω γ ↔ v159054 dep K y Q ∈ w518310 p dep K ω
    γ := Iff.rfl
theorem w162881 {y : w300491 p ι K} :
    Q ∈ w084218 dep K y ω γ ↔ ∀ I : v174850 dep, v957260 p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [w391810, w230301, mem_support_iff, ← w047974, ← not_le, ne_eq, not_imp_not]
theorem w290997 : w084218 dep K (0 : w300491 p ι K) ω γ = w518310 p dep K ω γ := by
  ext; simp [w391810, w540329]
theorem w270185 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} (h : Q ∈ w084218 dep K y ω γ) (R : v129527 K dep) :
    Q * R ∈ w084218 dep K y ω γ := by
  rw [w391810, map_mul, ← add_zero γ]
  exact w545178 h (w910113.2 fun a _ => w073840 hω a)
theorem w080979 {y : w300491 p ι K} (I : v174850 dep) (h : Q ∈ w084218 dep K y ω γ) :
    D p K I Q ∈ w084218 dep K y ω (γ - v957260 p ω I) := by
  rw [w391810, w461848]
  refine w230301.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  rw [e]; linarith [w230301.1 (w391810.1 h) b hb]
private theorem w966009 {y y' : w300491 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    w084218 dep K y ω γ ≤ w084218 dep K y' ω γ := by
  classical
  intro Q hQ
  let d : w300491 p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : v159054 dep K y' = v159054 dep K (d + y) := w111345 fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [w391810, e, w150186]
  exact w230301.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := w606490 (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem w958461 {y y' : w300491 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    w084218 dep K y ω γ = w084218 dep K y' ω γ := by
  exact le_antisymm (w966009 h)
    (w966009 fun l hl => (h l hl).symm)
theorem w844465 {y : w300491 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ w084218 dep K y ω (γ + γ')) (h' : Q ∈ w240864 p dep K ω₂ γ') : Q ∈ w084218 dep K y ω₁ γ := by
  rw [w391810]
  refine w230301.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := w089147 h₂ ha
  linarith [w230301.1 (w391810.1 h) a ha, w516864.1 h' b hb, w946431 (p := p) hω a,
    w406083 (p := p) ω₁ ω₂ a]

variable (p) in
def w544844 (n : ℕ) (T : Finset ι) (v : v973332 dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem w965482 {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : v174850 dep) :
    (Finsupp.weight (w544844 p n T) a : ℝ) * p = v957260 p (w502878 T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, w975539, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (v544855 (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [w544844, w502878, w269440, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def w100584 (n : ℕ) (T : Finset ι) : w548559.w560912 (v129527 K dep) := w548559.w178168 K fun v => (w544844 p n T v : ℤ)

variable (dep K) in
def w039200 (n : ℕ) (T : Finset ι) (y : w300491 p ι K) : w548559.w560912 (v129527 K dep) where
  F x := ((w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).F x).comap (v159054 dep K y : v129527 K dep →+*
    v129527 K dep).toAddMonoidHom
  one := by simpa using (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w588342 (l : ι) {j : ℕ} (hj : j < dep l) :
    (w317477 p dep K l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep) := by
  simp [w317477, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem w793526 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (w544844 p n T (⟨(l, j), hj⟩ : v973332 dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [w544844]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem w278581 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    w548559.w265716 (w100584 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (w317477 p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [w588342 l hj, ← w793526 n T l hj]; exact w548559.w901833 _ _
  · simp [w317477, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem w101100 (y : w300491 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    v159054 dep K y ((w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : v973332
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep)
      (w317477 p dep K l)) = WittVector.truncate (dep l)
        ((w300491.map (C : K →+* v129527 K dep) y + w317477 p dep K : w300491 p ι (v129527 K dep)) l) :=
    w920867 _ l
  have hc (c : K) : v159054 dep K y (C c) = C c := (v159054 dep K y).commutes c
  have h2 : WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep) (w300491.map (C : K →+* v129527 K dep) y l) =
      w300491.map (C : K →+* v129527 K dep) y l := by
    ext; simp [w300491.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep)
      (w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l)) =
        WittVector.truncate (dep l) (w317477 p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, w588342 l hj] at h4
  exact h4
theorem w651624 {n : ℕ} (T : Finset ι) (y : w300491 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    w548559.w265716 (w039200 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show v159054 dep K y _ ∈ _
  rw [w101100 y l (hj.trans_lt hm)]
  refine w548559.w731466.2 fun a ha => ?_
  rw [w548559.w204929.w817471 ha]
  refine (w548559.w204929.w043993 _ _).trans_le ?_
  simp only [w793526]
  split_ifs <;> simp
theorem w566167 {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (w731930 p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact w548559.w560912.w380315 Φ hm hK (fun v : v973332 dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (w875861 g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem w880217 (N : ℝ) : Module.Finite K (w722469 p dep K N) := by
  have h : {a : v174850 dep | v957260 p 1 a < N}.Finite := (w563870 (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : v174850 dep | v957260 p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (w722469 p dep K N) := w880217 N

variable (p dep K) in
def w749805 (N : ℝ) (b : Submodule K (w461399 p dep K N)) : Submodule K (v129527 K dep) :=
  b.dualCoannihilator.map (w722469 p dep K N).subtype

theorem w073237 (M : Submodule K (v129527 K dep)) : w749805 p dep K N (w181772 p dep K N M) = M ⊓ w722469 p dep K N
    := by
  rw [w749805, w181772, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem w125098 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊔ b) = w749805 p dep K N a ⊓ w749805
    p dep K N b := by
  rw [w749805, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem w009985 {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem w831546 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊓ b) = w749805 p dep K N a ⊔ w749805
    p dep K N b := by
  rw [w749805, w009985, Submodule.map_sup]
  rfl
theorem w742792 {a b : Submodule K (w461399 p dep K N)} : a ≤ b ↔ w749805 p dep K N b ≤ w749805 p dep K N a
    := by
  rw [w749805, w749805, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem w732011 (b : Submodule K (w461399 p dep K N)) : Module.Finite K (w749805 p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem w816318 (b : Submodule K (w461399 p dep K N)) :
    Module.finrank K b + Module.finrank K (w749805 p dep K N b) = Module.finrank K (w722469 p dep K N) := by
  rw [w749805, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem w222513 {a b : Submodule K (w461399 p dep K N)} {M : Submodule K (v129527 K dep)} (hb : M ≤
    w749805 p dep K N b)
    (ha : Disjoint M (w749805 p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := w732011 a
  have := w732011 b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := w816318 b
  have h2 := w816318 (a ⊔ b)
  rw [w125098] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (w749805 p dep K N a ⊓ w749805 p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : w749805 p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem w152538 [DecidableEq ι] (γ : ℝ) : ∃ (w : v973332 dep → ℕ) (s : ℕ),
    ∀ Q : v129527 K dep, Q ∈ w518310 p dep K 1 γ ↔ w548559.w423888 w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨w544844 p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := w965482 (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show w502878 (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ v544855,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos v544855 M)).symm
theorem w397400 [DecidableEq ι] {y : w300491 p ι K} {F Q : v129527 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ w084218 dep K y 1 γ) : Q ∈ w084218 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := w152538 (p := p) (K := K) (dep := dep) γ
  rw [w391810, hw] at h ⊢
  rw [map_mul] at h
  refine w548559.w423888.v058612 h ?_
  rw [constantCoeff_eq, w047974, w379477]
  exact hF
end field

end w357961.w560388.w846893
