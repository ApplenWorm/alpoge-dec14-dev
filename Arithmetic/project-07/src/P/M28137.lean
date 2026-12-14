module
public import P.M44118
public import Q.M54411

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem v544855 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem w221478 (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem w097386 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem w975539 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem w406083 (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  simp only [w975539, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem w279171 [DecidableEq ι] (l : ι) : w731930 p (0 : v174850 dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem w466836 [DecidableEq ι] (a b : v174850 dep) (l : ι) : w731930 p (a + b) l = w731930 p a l + w731930 p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem w122871 [DecidableEq ι] (v : v973332 dep) (k : ℕ) (l : ι) :
    w731930 p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [w731930, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem w267481 (v : v973332 dep) : 0 < w269440 p v := by
  exact div_pos (pow_pos v544855 _) (pow_pos v544855 _)
theorem w300495 (v : v973332 dep) : w269440 p v ≤ 1 := by
  rw [w269440, div_le_one (pow_pos v544855 _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem w763942 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b := map_add _ _ _
theorem w073840 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : v174850 dep) : 0 ≤ v957260 p ω a := by
  rw [w975539]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (w267481 v).le)
theorem w946431 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : v174850 dep) : v957260 p ω a ≤ v957260 p ω' a := by
  rw [w975539, w975539]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (w267481 v).le) (Nat.cast_nonneg _)
theorem w723958 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ l, ω l * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w097386, w279171]
  | add a b ha hb =>
    rw [w763942, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w466836]; push_cast; ring
  | single v k =>
    rw [w221478, Finset.sum_eq_single v.1.1]
    · rw [w122871, ite_eq_left rfl, w269440]; push_cast; ring
    · intro l _ hl
      rw [w122871, ite_eq_right hl.symm]; simp
    · simp
theorem w563870 [Finite ι] (γ : ℝ) : {a : v174850 dep | v957260 p 1 a ≤ γ}.Finite := by
  classical
  let b : v174850 dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / w269440 p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : v957260 p 1 a = v957260 p 1 (a.erase v) + v957260 p 1 (Finsupp.single v (a v)) := by
    rw [← w763942, Finsupp.erase_add_single]
  have w220781 : 0 ≤ v957260 p 1 (a.erase v) := w073840 (fun _ => zero_le_one) _
  have w573381 : (a v : ℝ) * w269440 p v ≤ γ := by
    have ha' : v957260 p 1 a ≤ γ := ha
    rw [hsplit, w221478, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / w269440 p v⌉₊ : ℕ) := ((le_div_iff₀ (w267481 v)).2 w573381).trans (Nat.le_ceil _)
  exact_mod_cast hceil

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
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem w294710 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w271546 p dep K ω γ') : Q * R ∈ w271546 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  exact (w763942 ω b c).trans_le (add_le_add (w606670.1 h b hb) (w606670.1 h' c hc))
theorem w888703 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w240864 p dep K ω γ') : Q * R ∈ w240864 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  exact (w763942 ω b c).trans_lt (add_lt_add_of_le_of_lt (w606670.1 h b hb) (w516864.1 h' c hc))
theorem w262550 (h : Q ∈ w360719 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w360719 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  exact (add_le_add (w910113.1 h b hb) (w910113.1 h' c hc)).trans_eq (w763942 ω b c).symm
theorem w545178 (h : Q ∈ w518310 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w518310 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  exact (add_lt_add_of_lt_of_le (w230301.1 h b hb) (w910113.1 h' c hc)).trans_eq (w763942 ω b c).symm
theorem w256183 (h : Q ∈ w548977 p dep K ω γ) (h' : R ∈ w548977 p dep K ω γ') : Q * R ∈ w548977 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  exact (w763942 ω b c).trans (congrArg₂ (· + ·) (w423200.1 h b hb) (w423200.1 h' c hc))

omit [Fact p.Prime] in
private theorem w094232 {a : v174850 dep} (ha : a ∈ (1 : v129527 K dep).support) : v957260 p ω a = 0 := by
  rw [← C_1] at ha
  rw [w548559.w204929.w431434 ha, w097386]

theorem w539713 (h : Q ∈ w271546 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w271546 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w606670.2 fun a ha => (w094232 ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w294710 ih h
theorem w034142 (h : Q ∈ w360719 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w360719 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w910113.2 fun a ha => (w094232 ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w262550 ih h
theorem w595802 (h : Q ∈ w548977 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w548977 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w423200.2 fun a ha => w094232 ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w256183 ih h

variable [Fintype ι] [DecidableEq ι]

private theorem w834211 {I a : v174850 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b - v957260 p ω I := by
  obtain ⟨b, hb, e⟩ := w166669 ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [w723958, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem w089147 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} {a : v174850 dep} (ha : a ∈ (v159054 dep K y Q).support) :
    ∃ b ∈ Q.support, v957260 p ω a ≤ v957260 p ω b := by
  obtain ⟨b, hb, e, -⟩ := w663388 ha
  refine ⟨b, hb, ?_⟩
  rw [w723958, w723958]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (w731930 p a l : ℝ) ≤ w731930 p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := v544855
  gcongr

private theorem w606490 {y : w300491 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : v174850 dep}
    (ha : a ∈ (v159054 dep K y Q).support) : ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b := by
  obtain ⟨b, hb, -, e⟩ := w663388 ha
  refine ⟨b, hb, ?_⟩
  rw [w723958, w723958]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem w780248 (I : v174850 dep) (h : Q ∈ w271546 p dep K ω γ) : D p K I Q ∈ w271546 p dep K ω (γ - v957260 p ω I) := by
  refine w606670.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  linarith [w606670.1 h b hb]
theorem w168005 (I : v174850 dep) (h : Q ∈ w548977 p dep K ω γ) : D p K I Q ∈ w548977 p dep K ω (γ - v957260 p ω I) := by
  refine w423200.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  rw [e, w423200.1 h b hb]
theorem w987774 (hω : ∀ l, 0 ≤ ω l) (y : w300491 p ι K) (h : Q ∈ w240864 p dep K ω γ) : v159054 dep K y Q ∈ w240864 p dep K ω γ := by
  refine w516864.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w089147 hω ha
  exact e.trans_lt (w516864.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem w391810 {y : w300491 p ι K} : Q ∈ w084218 dep K y ω γ ↔ v159054 dep K y Q ∈ w518310 p dep K ω γ := Iff.rfl

theorem w162881 {y : w300491 p ι K} :
    Q ∈ w084218 dep K y ω γ ↔ ∀ I : v174850 dep, v957260 p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [w391810, w230301]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, w047974, ← not_le, not_imp_not]
theorem w290997 : w084218 dep K (0 : w300491 p ι K) ω γ = w518310 p dep K ω γ := by
  ext Q
  rw [w391810, w540329, AlgHom.id_apply]
theorem w270185 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} (h : Q ∈ w084218 dep K y ω γ) (R : v129527 K dep) :
    Q * R ∈ w084218 dep K y ω γ := by
  rw [w391810, map_mul, ← add_zero γ]
  exact w545178 (w391810.1 h) (w910113.2 fun a _ => w073840 hω a)
theorem w080979 {y : w300491 p ι K} (I : v174850 dep) (h : Q ∈ w084218 dep K y ω γ) :
    D p K I Q ∈ w084218 dep K y ω (γ - v957260 p ω I) := by
  rw [w391810, w461848]
  refine w230301.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w834211 ha ω
  linarith [w230301.1 (w391810.1 h) b hb]

private theorem w966009 {y y' : w300491 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    w084218 dep K y ω γ ≤ w084218 dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : w300491 p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : v159054 dep K y' = v159054 dep K (δ + y) := by
    refine w111345 fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [w391810, hδ, w150186]
  refine w230301.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := w606490 (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (w230301.1 (w391810.1 hQ) b hb).trans_eq e.symm

theorem w958461 {y y' : w300491 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    w084218 dep K y ω γ = w084218 dep K y' ω γ := by
  exact le_antisymm (w966009 h) (w966009 fun l hl => (h l hl).symm)
theorem w844465 {y : w300491 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ w084218 dep K y ω (γ + γ')) (h' : Q ∈ w240864 p dep K ω₂ γ') : Q ∈ w084218 dep K y ω₁ γ := by
  refine w391810.2 (w230301.2 fun a ha => ?_)
  have h1 : γ + γ' < v957260 p ω a := w230301.1 (w391810.1 h) a ha
  have h2 : v957260 p ω₂ a < γ' := w516864.1 (w987774 h₂ y h') a ha
  have h3 : v957260 p ω a ≤ v957260 p ω₁ a + v957260 p ω₂ a := (w946431 hω a).trans_eq (w406083 ω₁ ω₂ a)
  linarith

variable (p) in
def w544844 (n : ℕ) (T : Finset ι) (v : v973332 dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem w965482 {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : v174850 dep) :
    (Finsupp.weight (w544844 p n T) a : ℝ) * p = v957260 p (w502878 T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w097386]
  | add a b ha hb => rw [map_add, w763942, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := v544855.ne'
    rw [Finsupp.weight_single, w221478, w544844, w502878, w269440, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def w100584 (n : ℕ) (T : Finset ι) : w548559.w560912 (v129527 K dep) := w548559.w178168 K fun v => (w544844 p n T v : ℤ)

variable (dep K) in
def w039200 (n : ℕ) (T : Finset ι) (y : w300491 p ι K) : w548559.w560912 (v129527 K dep) where
  F x := ((w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).F x).comap (v159054 dep K y : v129527 K dep →+* v129527 K dep).toAddMonoidHom
  one := by simpa using (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w588342 (l : ι) {j : ℕ} (hj : j < dep l) :
    (w317477 p dep K l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem w793526 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (w544844 p n T (⟨(l, j), hj⟩ : v973332 dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [w544844, hl, pow_add, mul_comm]
  · simp [w544844, hl]

theorem w278581 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    w548559.w265716 (w100584 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (w317477 p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [w588342 l hj, ← w793526 n T l hj]
    exact w548559.w901833 (fun v => (w544844 p n T v : ℤ)) _
  · have h0 : (w317477 p dep K l).coeff j = 0 := by simp [w317477, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem w101100 (y : w300491 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    v159054 dep K y ((w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : v973332 dep) := by
  have hC : WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep) (w300491.map (C : K →+* v129527 K dep) y l) =
      w300491.map (C : K →+* v129527 K dep) y l := by
    ext1 i
    simp only [w300491.map, WittVector.map_coeff]
    exact (v159054 dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep) (w317477 p dep K l)) =
      WittVector.truncate (dep l) (w300491.map (C : K →+* v129527 K dep) y l + w317477 p dep K l) :=
    w920867 (w300491.map (C : K →+* v129527 K dep) y + w317477 p dep K) l
  have w592256 : WittVector.truncate (dep l) (WittVector.map (v159054 dep K y : v129527 K dep →+* v129527 K dep)
      (w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l)) = WittVector.truncate (dep l) (w317477 p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) w592256
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, w588342 l hj] at hj'
  exact hj'

theorem w651624 {n : ℕ} (T : Finset ι) (y : w300491 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    w548559.w265716 (w039200 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(w544844 p n T (⟨(l, j), hj⟩ : v973332 dep) : ℤ) := by
    rw [w793526]
    split_ifs <;> ring
  have hX := w548559.w901833 (R := K) (fun v : v973332 dep => -(w544844 p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change v159054 dep K y _ ∈ (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).F _
  rw [w101100 y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem w186963 (g : ι → ℤ) (a : v174850 dep) :
    Finsupp.weight (fun v : v973332 dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (w731930 p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w279171]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w466836]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [w122871, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [w122871, ite_eq_right hl.symm]; simp
    · simp

theorem w566167 {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (w731930 p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.w380315 hm hK (fun v : v973332 dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [w186963]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem w880217 (N : ℝ) : Module.Finite K (w722469 p dep K N) := by
  have hfin : {a : v174850 dep | v957260 p 1 a < N}.Finite :=
    (w563870 (p := p) N).subset fun a (ha : v957260 p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : v174850 dep | v957260 p 1 a < N})

instance (N : ℝ) : Module.Finite K (w722469 p dep K N) := w880217 N

variable (p dep K) in
def w749805 (N : ℝ) (b : Submodule K (w461399 p dep K N)) : Submodule K (v129527 K dep) :=
  b.dualCoannihilator.map (w722469 p dep K N).subtype

theorem w073237 (M : Submodule K (v129527 K dep)) : w749805 p dep K N (w181772 p dep K N M) = M ⊓ w722469 p dep K N := by
  rw [w749805, w181772, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem w125098 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊔ b) = w749805 p dep K N a ⊓ w749805 p dep K N b := by
  rw [w749805, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (w722469 p dep K N).injective_subtype]
  rfl

private theorem w009985 {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem w831546 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊓ b) = w749805 p dep K N a ⊔ w749805 p dep K N b := by
  rw [w749805, w009985, Submodule.map_sup]
  rfl
theorem w742792 {a b : Submodule K (w461399 p dep K N)} : a ≤ b ↔ w749805 p dep K N b ≤ w749805 p dep K N a := by
  rw [w749805, w749805, Submodule.map_le_map_iff_of_injective (w722469 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem w732011 (b : Submodule K (w461399 p dep K N)) : Module.Finite K (w749805 p dep K N b) :=
  Module.Finite.map _ _

private theorem w816318 (b : Submodule K (w461399 p dep K N)) :
    Module.finrank K b + Module.finrank K (w749805 p dep K N b) = Module.finrank K (w722469 p dep K N) := by
  rw [w749805, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem w222513 {a b : Submodule K (w461399 p dep K N)} {M : Submodule K (v129527 K dep)} (hb : M ≤ w749805 p dep K N b)
    (ha : Disjoint M (w749805 p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := w732011 b
  have := w732011 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ w749805 p dep K N (a ⊔ b) ≤ w749805 p dep K N b := sup_le hb (w742792.1 le_sup_right)
  have hdis : M ⊓ w749805 p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (w742792.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (w749805 p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := w816318 b
  have h4 := w816318 (a ⊔ b)
  omega

private theorem w152538 [DecidableEq ι] (γ : ℝ) : ∃ (w : v973332 dep → ℕ) (s : ℕ),
    ∀ Q : v129527 K dep, Q ∈ w518310 p dep K 1 γ ↔ w548559.w423888 w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have w313712 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨w544844 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := w965482 (p := p) hn Finset.univ a
  rw [w313712] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ v544855, hw,
    mul_lt_mul_iff_left₀ (pow_pos v544855 n)]
  rfl

theorem w397400 [DecidableEq ι] {y : w300491 p ι K} {F Q : v129527 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ w084218 dep K y 1 γ) : Q ∈ w084218 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := w152538 (p := p) (dep := dep) (K := K) γ
  rw [w391810, hw] at h ⊢
  rw [map_mul] at h
  refine h.v058612 ?_
  have hc : constantCoeff (v159054 dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, w047974, w379477, Module.End.one_apply]
  rwa [hc]
end field

end w357961.w560388.w846893
