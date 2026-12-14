module
public import P.M28137

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w270500
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ} {K : Type} [CommRing K]

def w405203 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (v : v973332 w103486) : v973332 dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, w103486 k = dep (φ k))

omit [Fact p.Prime] in
theorem w195429 : ev K w103486 (fun k => w317477 p dep K (φ k)) = rename (w405203 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have w573381 : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [w695311, rename_X, w317477, WittVector.coeff_mk, dite_eq_left w573381]
  rfl

theorem w023259 (k : κ) :
    WittVector.map (rename (w405203 φ h) : v129527 K w103486 →ₐ[K] v129527 K dep).toRingHom (w317477 p w103486 K k) = w317477 p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, w317477, w317477, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < w103486 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem w772912 (ω : ι → ℝ) (a : v174850 w103486) :
    v957260 p ω (Finsupp.mapDomain (w405203 φ h) a) = v957260 p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [Finsupp.mapDomain_add, v957260, v957260, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, v957260, v957260, Finsupp.weight_single, Finsupp.weight_single]
    simp only [w405203, w269440, h]

omit [Fact p.Prime] in
theorem w682818 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K w103486} (hQ : Q ∈ w271546 p w103486 K (fun k => ω (φ k)) γ) :
    rename (w405203 φ h) Q ∈ w271546 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show v957260 p ω _ ≤ γ
  rw [w772912]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}

omit [Fact p.Prime] in
theorem w221478 (v : v973332 dep) (k : ℕ) : v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]

theorem w236240 (v : v973332 dep) (k : ℕ) : (X v ^ k : v129527 K dep) ∈ w548977 p dep K ω (k * (ω v.1.1 * w269440 p v)) := by
  classical
  rw [w423200, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w221478]

theorem w123060 (hQ : Q ∈ w548977 p dep K ω γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => (w423200.1 hQ a ha).le

theorem w215250 (hQ : Q ∈ w548977 p dep K ω γ) : Q ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => (w423200.1 hQ a ha).ge

theorem w778541 (hQ : Q ∈ w360719 p dep K ω γ) (hγ : γ' < γ) : Q ∈ w518310 p dep K ω γ' :=
  w230301.2 fun a ha => hγ.trans_le (w910113.1 hQ a ha)

theorem w521463 (hQ : Q ∈ w271546 p dep K ω γ) (hγ : γ < γ') : Q ∈ w240864 p dep K ω γ' :=
  w516864.2 fun a ha => (w606670.1 hQ a ha).trans_lt hγ

theorem w451970 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ w518310 p dep K ω γ) (R : v129527 K dep) : Q * R ∈ w518310 p dep K ω γ := by
  simpa using w545178 hQ (w910113.2 fun a _ => w073840 hω a : R ∈ w360719 p dep K ω 0)

theorem w309182 {v : v973332 dep} {k : ℕ} (hQ : X v ^ k * Q ∈ w240864 p dep K ω γ) :
    Q ∈ w240864 p dep K ω (γ - k * (ω v.1.1 * w269440 p v)) := by
  refine w516864.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := w516864.1 hQ _ hm
  rw [w763942, w221478] at this
  linarith

theorem w524617 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem w014659 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ w502878 T l := by
  unfold w502878; split_ifs <;> norm_num

theorem w263582 [Fintype ι] [DecidableEq ι] : w502878 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [w502878]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem w994173 : Monotone (w100584 p dep K n T).F := w548559.w957124 _

omit [Fact p.Prime] in
theorem w475253 (c : K) : algebraMap K (v129527 K dep) c ∈ (w100584 p dep K n T).F 0 := w548559.w789809 _ c

theorem w543727 (y : w300491 p ι K) : Monotone (w039200 dep K n T y).F :=
  fun _ _ hx _ hQ => w548559.w957124 (R := K) (fun v : v973332 dep => -(w544844 p n T v : ℤ)) hx hQ

theorem w850413 (y : w300491 p ι K) (c : K) : algebraMap K (v129527 K dep) c ∈ (w039200 dep K n T y).F 0 := by
  show v159054 dep K y (algebraMap K (v129527 K dep) c) ∈ (w548559.w178168 K fun v : v973332 dep => -(w544844 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact w548559.w789809 _ c

theorem w957321 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (w100584 p dep K n T).F x) :
    Q ∈ w271546 p dep K (w502878 T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine w606670.2 fun a ha => ?_
  have h1 := w548559.w731466.1 hQ a ha
  rw [w548559.w891024] at h1
  have h2 : ((Finsupp.weight (w544844 p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← w965482 hn]
  gcongr

theorem w715585 (hn : ∀ l, dep l ≤ n) {y : w300491 p ι K} {s : ℕ} (hQ : Q ∈ (w039200 dep K n T y).F (-s)) :
    v159054 dep K y Q ∈ w360719 p dep K (w502878 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine w910113.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (w544844 p n T) a := w548559.w978790.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (w544844 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← w965482 hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem w846341 (a : v174850 fun _ : κ => m + 1) :
    v957260 p 1 a = (∑ l, w731930 p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [w723958, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem w435199 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : w300491 p κ (v129527 K dep)}
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) Finset.univ) c m (z l)) {A : v129527 K fun _ : κ => m + 1}
    (hA : A ∈ w271546 p _ K 1 γ) : ev K _ z A ∈ w271546 p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := w566167 (Q := A) (w100584 p dep K (m + 1) Finset.univ) w994173 w475253 (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := w606670.1 hA a ha
      rw [w846341, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := w957321 hn h1
  rw [w263582] at h3
  refine w606670.2 fun a ha => (w606670.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem w368468 (hn : ∀ l, dep l ≤ m + 1) {y : w300491 p ι K} {η : w300491 p κ (v129527 K dep)}
    (hη : ∀ l, w548559.w265716 (w039200 dep K (m + 1) T y) (-1) m (η l)) (I : v174850 fun _ : κ => m + 1) :
    v159054 dep K y (ev K _ η (monomial I 1)) ∈ w360719 p dep K (w502878 T) (v957260 p 1 I) := by
  classical
  rw [w846341]
  refine w715585 hn (w566167 _ (w543727 y) (w850413 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end w357961.w560388.w846893.w270500
