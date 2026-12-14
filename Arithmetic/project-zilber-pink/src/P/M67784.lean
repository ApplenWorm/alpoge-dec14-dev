module
public import P.M96923

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w360855
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : v129527 K dep}

theorem w333856 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ w271546 p dep K ω' γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => by linarith [w946431 (p := p) hω a, w606670.1 h a ha]

theorem w239601 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ w240864 p dep K ω' γ) : Q ∈ w240864 p dep K ω γ' :=
  w516864.2 fun a ha => ((w946431 hω a).trans_lt (w516864.1 h a ha)).trans_le hγ

theorem w252369 (h : Q ∈ w240864 p dep K ω γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => (w516864.1 h a ha).le

theorem w123060 (h : Q ∈ w548977 p dep K ω γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => le_of_eq (w423200.1 h a ha)

theorem w215250 (h : Q ∈ w548977 p dep K ω γ) : Q ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => ge_of_eq (w423200.1 h a ha)

theorem w778541 (hγ : γ' < γ) (h : Q ∈ w360719 p dep K ω γ) : Q ∈ w518310 p dep K ω γ' :=
  w230301.2 fun a ha => lt_of_lt_of_le hγ (w910113.1 h a ha)

theorem w772503 (hω : ∀ l, 0 ≤ ω l) (Q : v129527 K dep) : Q ∈ w360719 p dep K ω 0 :=
  w910113.2 fun a _ => w073840 hω a

theorem w143506 (ω : ι → ℝ) (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w548977 p dep K ω (ω v.1.1 * w269440 p v) := w423200.2 fun a ha => by
  classical
  obtain rfl := Finset.mem_singleton.1
    (support_monomial_subset (s := Finsupp.single v 1) (a := (1 : K)) ha)
  rw [v957260, Finsupp.weight_single, one_smul]

omit [Fact p.Prime] in
theorem w840648 (τ : ℝ) (a : v174850 dep) : v957260 p (fun _ => τ) a = τ * v957260 p 1 a := by
  induction a using Finsupp.induction_linear with
  | zero => simp only [v957260, map_zero, mul_zero]
  | add a b ha hb => simp only [v957260, map_add] at ha hb ⊢; rw [ha, hb, mul_add]
  | single v k => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

variable [DecidableEq ι]

theorem w014659 (T : Finset ι) (l : ι) : 0 ≤ w502878 T l := by
  by_cases hl : l ∈ T <;> simp [w502878, hl]

theorem w098932 (T : Finset ι) (l : ι) : w502878 T l ≤ (1 : ι → ℝ) l := by
  unfold w502878; split_ifs <;> norm_num

theorem w263582 [Fintype ι] : w502878 (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

omit [Fact p.Prime] [DecidableEq ι] in
private theorem w942796 (u : v973332 dep → ℕ) (a : v174850 dep) :
    Finsupp.weight (fun v => (u v : ℤ)) a = (Finsupp.weight u a : ℤ) ∧
      Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Nat.cast_add, ha.1, ha.2, hb.1, hb.2, neg_add, and_self]
  | single v k => simp [Finsupp.weight_single]

theorem w957321 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ}
    (h : Q ∈ (w100584 p dep K n T).F k) :
    Q ∈ w271546 p dep K (w502878 T) (k * p / (p : ℝ) ^ n) := w606670.2 fun a ha => by
  have h1 := w548559.w731466.1 h a ha
  rw [(w942796 _ a).1] at h1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← w965482 hn]
  gcongr; exact_mod_cast h1

theorem w715585 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : w300491 p ι K} {k : ℤ}
    (h : Q ∈ (w039200 dep K n T y).F (-k)) :
    v159054 dep K y Q ∈ w360719 p dep K (w502878 T) (k * p / (p : ℝ) ^ n) := w910113.2 fun a ha => by
  have h1 := w548559.w731466.1 h a ha
  rw [(w942796 _ a).2, neg_le_neg_iff] at h1
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← w965482 hn]
  gcongr; exact_mod_cast h1

section point
variable {d m : ℕ}

theorem w942560 {S : Type} [CommRing S] [Algebra K S] {Φ : w548559.w560912 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p (Fin d) S} {g : ℤ}
    (hz : ∀ l, w548559.w265716 Φ g m (z l)) (I : v174850 (w158898 d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (w731930 p I l : ℤ)) := by
  refine w566167 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.le_of_lt_succ hj)) ?_
  intro a ha; obtain rfl := Finset.mem_singleton.1 (by classical exact support_monomial_subset ha)
  exact (Finset.mul_sum _ _ _).ge

private theorem w195980 (g : ℤ) (I : v174850 (w158898 d (m + 1))) :
    ((g * ∑ l, (w731930 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * v957260 p 1 I := by
  rw [w723958, Finset.mul_sum]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.one_apply, w158898]; ring

theorem w560351 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p (Fin d) (v129527 K dep)}
    {g : ℤ} (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) (I : v174850 (w158898 d (m + 1)))
    (c : K) : ev K _ z (monomial I c) ∈ w271546 p dep K (w502878 T) (g * v957260 p 1 I) :=
  w195980 (p := p) g I ▸ w957321 hn (w942560 (Φ := w100584 p dep K (m + 1) T)
    (w548559.w957124 _) (fun c => w548559.w789809 _ c) hz I c)

theorem w435199 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p (Fin d) (v129527 K dep)} {g : ℤ}
    (hg : 0 ≤ g) (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l))
    {A : v129527 K (w158898 d (m + 1))} (hA : A ∈ w271546 p _ K 1 γ) :
    ev K _ z A ∈ w271546 p dep K (w502878 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha => w333856 (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (by exact_mod_cast hg))
    (w560351 hn hz a _)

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
