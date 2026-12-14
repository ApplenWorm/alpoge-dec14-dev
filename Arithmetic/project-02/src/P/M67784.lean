module
public import P.M96923

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w360855
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : v129527 K dep}

theorem w333856 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ w271546 p dep K ω' γ) : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => ((w946431 hω a).trans (w606670.1 h a ha)).trans hγ

theorem w239601 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ w240864 p dep K ω' γ) : Q ∈ w240864 p dep K ω γ' :=
  w516864.2 fun a ha => ((w946431 hω a).trans_lt (w516864.1 h a ha)).trans_le hγ

theorem w252369 (h : Q ∈ w240864 p dep K ω γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => (w516864.1 h a ha).le

theorem w123060 (h : Q ∈ w548977 p dep K ω γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => (w423200.1 h a ha).le

theorem w215250 (h : Q ∈ w548977 p dep K ω γ) : Q ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => (w423200.1 h a ha).ge

theorem w778541 (hγ : γ' < γ) (h : Q ∈ w360719 p dep K ω γ) : Q ∈ w518310 p dep K ω γ' :=
  w230301.2 fun a ha => hγ.trans_le (w910113.1 h a ha)

theorem w772503 (hω : ∀ l, 0 ≤ ω l) (Q : v129527 K dep) : Q ∈ w360719 p dep K ω 0 :=
  w910113.2 fun a _ => w073840 hω a

theorem w143506 (ω : ι → ℝ) (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K ω (ω v.1.1 * w269440 p v) :=
  w423200.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, v957260, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem w840648 (τ : ℝ) (a : v174850 dep) : v957260 p (fun _ => τ) a = τ * v957260 p 1 a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem w014659 (T : Finset ι) (l : ι) : 0 ≤ w502878 T l := by
  unfold w502878; split_ifs <;> norm_num

theorem w098932 (T : Finset ι) (l : ι) : w502878 T l ≤ (1 : ι → ℝ) l := by
  unfold w502878; split_ifs <;> norm_num

theorem w263582 [Fintype ι] : w502878 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [w502878]

omit [Fact p.Prime] in
private theorem w891024 (n : ℕ) (T : Finset ι) (a : v174850 dep) :
    Finsupp.weight (fun v => (w544844 p n T v : ℤ)) a = (Finsupp.weight (w544844 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem w108030 (n : ℕ) (T : Finset ι) (a : v174850 dep) :
    Finsupp.weight (fun v => -(w544844 p n T v : ℤ)) a = -(Finsupp.weight (w544844 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem w957321 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (w100584 p dep K n T).F k) :
    Q ∈ w271546 p dep K (w502878 T) (k * p / (p : ℝ) ^ n) := w606670.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := w548559.w731466.1 h a ha
  rw [w891024] at h1
  have h2 : ((Finsupp.weight (w544844 p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← w965482 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem w715585 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : w300491 p ι K} {k : ℤ}
    (h : Q ∈ (w039200 dep K n T y).F (-k)) :
    v159054 dep K y Q ∈ w360719 p dep K (w502878 T) (k * p / (p : ℝ) ^ n) := w910113.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := w548559.w731466.1 h a ha
  rw [w108030, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (w544844 p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← w965482 hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem w942560 {S : Type} [CommRing S] [Algebra K S] {Φ : w548559.w560912 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p (Fin d) S} {g : ℤ} (hz : ∀ l, w548559.w265716 Φ g m (z l))
    (I : v174850 (w158898 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (w731930 p I l : ℤ)) :=
  w566167 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem w195980 (g : ℤ) (I : v174850 (w158898 d (m + 1))) :
    ((g * ∑ l, (w731930 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * v957260 p 1 I := by
  rw [w723958]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem w560351 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p (Fin d) (v129527 K dep)} {g : ℤ}
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) (I : v174850 (w158898 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ w271546 p dep K (w502878 T) (g * v957260 p 1 I) := by
  rw [← w195980]
  exact w957321 hn (w942560 (Φ := w100584 p dep K (m + 1) T) (w548559.w957124 _)
    (fun c => w548559.w789809 _ c) hz I c)

theorem w435199 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p (Fin d) (v129527 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) {A : v129527 K (w158898 d (m + 1))}
    (hA : A ∈ w271546 p _ K 1 γ) : ev K _ z A ∈ w271546 p dep K (w502878 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => w333856 (fun _ => le_rfl) ?_ (w560351 hn hz a _)
  exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (by exact_mod_cast hg)

theorem w280978 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : w300491 p ι K} {z : w300491 p (Fin d) (v129527 K dep)}
    (hz : ∀ l, w548559.w265716 (w039200 dep K (m + 1) T y) (-1) m (z l)) {I : v174850 (w158898 d (m + 1))} (hI : γ < v957260 p 1 I) :
    ev K _ z (monomial I 1) ∈ w084218 dep K y (w502878 T) γ := by
  have h := w942560 (K := K) (Φ := w039200 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => w548559.w957124 _ hxy hP)
    (fun c => by
      show v159054 dep K y (algebraMap K _ c) ∈ (w548559.w178168 K _).F 0
      rw [AlgHom.commutes]
      exact w548559.w789809 _ c) hz I 1
  rw [neg_mul] at h
  have h' := w715585 hn h
  rw [w195980, Int.cast_one, one_mul] at h'
  exact w778541 hI h'
end point

end w357961.w560388.w846893.w360855
