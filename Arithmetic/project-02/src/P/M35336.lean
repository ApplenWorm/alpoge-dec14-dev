module
public import P.M76093

public section
namespace w439130.w250134.w618655
open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ}

private theorem w104209 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem w723077 [Fact p.Prime] {S L : Type} [CommRing S]
    {y y' : L → WittVector p S}
    (h : ∀ l, ∀ i < 2, (y l).coeff i = (y' l).coeff i) (F : MvPolynomial L ℤ) {j : ℕ}
    (hj : j < 2) : (aeval y F).coeff j = (aeval y' F).coeff j := by
  have key : WittVector.truncate 2 (aeval y F) = WittVector.truncate 2 (aeval y' F) := by
    have hy : (fun l => WittVector.truncate 2 (y l)) = fun l => WittVector.truncate 2 (y' l) :=
      funext fun l => TruncatedWittVector.ext fun i => by
        simpa only [WittVector.coeff_truncate] using h l i i.2
    rw [w104209, w104209, hy]
  simpa only [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨j, hj⟩ : Fin 2)) key

private theorem w980927 [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have w220495 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl w220495, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem w236990 [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem w044534 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (w236990 (p := p))
    rw [mul_add, w980927]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem v541640 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (w236990 (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section degrees
variable {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private theorem w193001 {a b : v129527 K dep} {g g' : ℝ} (ha : a ∈ w271546 p dep K ω g)
    (hb : b ∈ w271546 p dep K ω g') : a * b ∈ w271546 p dep K ω (g + g') := by
  classical
  rw [w271546, mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have hx' : v957260 p ω x ≤ g := ha hx
  have hy' : v957260 p ω y ≤ g' := hb hy
  change v957260 p ω (x + y) ≤ g + g'
  rw [v957260, map_add]
  exact add_le_add hx' hy'

private theorem w879107 (c : K) {g : ℝ} (hg : 0 ≤ g) : C c ∈ w271546 p dep K ω g := by
  classical
  rw [w271546, mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    exact mem_support_iff.1 hm (by rw [coeff_C, ite_eq_right_iff.2 fun h' => (h h'.symm).elim])
  subst hm0
  change v957260 p ω 0 ≤ g
  rwa [v957260, map_zero]

private theorem w825008 (v : v973332 dep) : (X v : v129527 K dep) ∈ w271546 p dep K ω (ω v.1.1 * w269440 p v) := by
  classical
  rw [w271546, mem_restrictSupport_iff, support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  change v957260 p ω _ ≤ _
  simp [v957260, Finsupp.weight_apply]

private theorem w256765 {a : v129527 K dep} {g : ℝ} (ha : a ∈ w271546 p dep K ω g) (k : ℕ) :
    a ^ k ∈ w271546 p dep K ω (k * g) := by
  induction k with
  | zero => simpa using w879107 (p := p) (dep := dep) (ω := ω) (1 : K) le_rfl
  | succ k ih =>
    rw [pow_succ]
    convert w193001 ih ha using 2
    push_cast
    ring

private def w747399 (ω : ι → ℝ) (g : ℝ) (a : WittVector p (v129527 K dep)) : Prop :=
  a.coeff 0 ∈ w271546 p dep K ω (g / p) ∧ a.coeff 1 ∈ w271546 p dep K ω g

private theorem w747399.mono {g g' : ℝ} {a : WittVector p (v129527 K dep)}
    (ha : w747399 ω g a) (h : g ≤ g') : w747399 ω g' a := by
  have hmono : ∀ {c c' : ℝ}, c ≤ c' → w271546 p dep K ω c ≤ w271546 p dep K ω c' := fun hc =>
    restrictSupport_mono _ fun m hm => le_trans hm hc
  exact ⟨hmono (div_le_div_of_nonneg_right h (Nat.cast_nonneg p)) ha.1, hmono h ha.2⟩

variable [hp : Fact p.Prime]

private theorem w349356 (g : ℝ) :
    w747399 ω g (0 : WittVector p (v129527 K dep)) := by
  simp [w747399, WittVector.zero_coeff]

private theorem w747399.add {g : ℝ} {a b : WittVector p (v129527 K dep)}
    (ha : w747399 ω g a) (hb : w747399 ω g b) : w747399 ω g (a + b) := by
  refine ⟨by simpa [WittVector.add_coeff_zero] using add_mem ha.1 hb.1, ?_⟩
  rw [w044534]
  refine add_mem (add_mem ha.2 hb.2) (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ico] at hi
  rw [← zsmul_eq_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  convert w193001 (w256765 ha.1 i) (w256765 hb.1 (p - i)) using 2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le, mul_div_cancel₀ _ hp0]

private theorem w747399.mul {g g' : ℝ} {a b : WittVector p (v129527 K dep)}
    (ha : w747399 ω g a) (hb : w747399 ω g' b) :
    w747399 ω (g + g') (a * b) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have w462571 : ∀ {c : ℝ} {x : v129527 K dep}, x ∈ w271546 p dep K ω (c / p) → x ^ p ∈ w271546 p dep K ω c :=
    fun hx => by simpa [mul_div_cancel₀ _ hp0] using w256765 hx p
  refine ⟨by simpa [WittVector.mul_coeff_zero, add_div] using w193001 ha.1 hb.1, ?_⟩
  rw [v541640, ← nsmul_eq_mul]
  exact add_mem (add_mem (w193001 (w462571 ha.1) hb.2) (w193001 ha.2 (w462571 hb.1)))
    (Submodule.smul_of_tower_mem _ _ (w193001 ha.2 hb.2))

private theorem w894038 (c : ℤ) :
    w747399 ω 0 (c : WittVector p (v129527 K dep)) := by
  have hc : ∀ j, (c : WittVector p (v129527 K dep)).coeff j = C ((c : WittVector p K).coeff j) := by
    intro j
    rw [← map_intCast (WittVector.map (p := p) (algebraMap K (v129527 K dep))), WittVector.map_coeff,
      algebraMap_eq]
  rw [w747399, hc, hc, zero_div]
  exact ⟨w879107 _ le_rfl, w879107 _ le_rfl⟩

private theorem w747399.pow {g : ℝ} {a : WittVector p (v129527 K dep)}
    (ha : w747399 ω g a) (k : ℕ) : w747399 ω (k * g) (a ^ k) := by
  induction k with
  | zero => simpa using w894038 (p := p) (ω := ω) (dep := dep) 1
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 2
    push_cast
    ring

private theorem w042889 {α : Type} (s : Finset α) (g : α → ℝ)
    (a : α → WittVector p (v129527 K dep)) (h : ∀ i ∈ s, w747399 ω (g i) (a i)) :
    w747399 ω (∑ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w894038 (p := p) (ω := ω) (dep := dep) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

variable {K ι : Type} [Field K]

private theorem w995281 (l : ι) {j : ℕ} (hj : j < 2) :
    (w317477 p (fun _ : ι => 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]

variable [hp : Fact p.Prime]

private theorem w129717 (τ : ι → ℝ) (l : ι) :
    w747399 τ (τ l) (w317477 p (fun _ : ι => 2) K l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · rw [w995281 l (j := 0) (by norm_num)]
    convert w825008 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 0), by norm_num⟩
      using 2
    simp [w269440]
    field_simp
  · rw [w995281 l (j := 1) (by norm_num)]
    convert w825008 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 1), by norm_num⟩
      using 2
    simp [w269440, hp0]

private theorem w980827 (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t) (hτ : ∀ l, τ l ≤ t)
    (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) {m : ι →₀ ℕ} (hm : m ∈ f.support) :
    ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ c * t :=
  calc ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ ∑ l ∈ m.support, (m l : ℝ) * t :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
    _ = (m.degree : ℝ) * t := by rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ c * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hm).trans hc) ht

private theorem w917431 (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ l, τ l ≤ t) (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) :
    w747399 τ (c * t) (w418905 p K f) := by
  classical
  have key : ∀ m ∈ f.support, w747399 τ (c * t)
      (aeval (w317477 p (fun _ : ι => 2) K) (monomial m (f.coeff m))) := by
    intro m hm
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    refine ((w894038 _).mul (w042889 m.support _ _
      fun l _ => (w129717 τ l).pow (m l))).mono ?_
    rw [zero_add]
    exact w980827 τ ht hτ f hc hm
  have hf : w418905 p K f =
      ∑ m ∈ f.support, aeval (w317477 p (fun _ : ι => 2) K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [w418905, as_sum f]
    exact map_sum _ _ _
  rw [hf]
  exact Finset.sum_induction _ _ (fun _ _ => w747399.add) (w349356 _) key

theorem w421013 : w856342 := by
  intro p _ K ι _ _ f
  refine ⟨fun c τ t hc ht hτ => w917431 τ ht hτ f hc, ?_,
    fun S _ _ x j hj => ?_⟩
  · have hf := w104209 (frobenius (v129527 K fun _ : ι => 2) p)
      (fun l => (w317477 p (fun _ : ι => 2) K l).coeff 0) f
    have h0 := w104209 (WittVector.constantCoeff (p := p) (R := v129527 K fun _ : ι => 2))
      (w317477 p (fun _ : ι => 2) K) f
    simp only [frobenius_def, WittVector.constantCoeff_apply] at hf h0
    rw [w899055, w418905, h0, hf, w199037, ← algebraMap_int_eq, aeval_map_algebraMap]
    rw [show p ^ (2 - 1) = p by norm_num]
    congr 1
  · calc ev K (fun _ : ι => 2) x ((w418905 p K f).coeff j)
        = (WittVector.map (ev K (fun _ : ι => 2) x).toRingHom (w418905 p K f)).coeff j :=
          (WittVector.map_coeff _ _ _).symm
      _ = (aeval (fun l => WittVector.map (ev K (fun _ : ι => 2) x).toRingHom
            (w317477 p (fun _ : ι => 2) K l)) f).coeff j := by rw [w418905, w104209]
      _ = (aeval x f).coeff j := w723077 (fun l i hi => by
            rw [WittVector.map_coeff, w995281 l hi]
            exact aeval_X (R := K) _ _) f hj

end w439130.w250134.w618655
