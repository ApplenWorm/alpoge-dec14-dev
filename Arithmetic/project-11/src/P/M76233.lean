import P.M26491
import P.M58801
import P.M08473
import P.M44118
import P.M28137
import Q.M31110

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial

section w724118

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : v973332 dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem w415493 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    0 ≤ Finsupp.weight (w724118 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [w724118, nsmul_eq_mul]; positivity

theorem w092448 {ι : Type} {dep : ι → ℕ} {a : v174850 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (w724118 p) a := by
  obtain ⟨v, w573381⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) w573381)
  · simp only [w724118, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 w573381)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [w724118, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem w341557 {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : v174850 dep) : Finsupp.weight (w724118 p) J = ∑ l, (w731930 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [w731930, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [w731930, w724118, Finsupp.weight_single]
    · intro l _ hl
      simp [w731930, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem w615456 {ι : Type} (n : ℕ) (a : v174850 fun _ : ι => n) :
    v957260 p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (w724118 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, w724118, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, w269440]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w017895 {ι : Type} {n : ℕ} (hn : 0 < n) (a : v174850 fun _ : ι => n) (k : ℝ) :
    v957260 p 1 a ≤ k ↔ (Finsupp.weight (w724118 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (w724118 p) a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← w615456, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem w420796 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : w759676.w330045 K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (w548559.w178168 K (w724118 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ w271546 p _ K 1 c := by
  refine w606670.2 fun a ha => (w017895 hn a c).2 ?_
  exact_mod_cast (w548559.w731466.1 hf a ha).trans hx

end w724118

section w739323
variable {σ S : Type} [CommRing S]

def w739323 (Φ : w548559.w560912 S) (w : (σ →₀ ℕ) →+ ℤ) : w548559.w560912 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem w024321 {Φ : w548559.w560912 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (w739323 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem w405972 {Φ : w548559.w560912 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (w739323 Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((w024321.1 hP) J)

theorem w890533 {Φ : w548559.w560912 S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (w739323 Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem w300543 {Φ : w548559.w560912 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (w739323 Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end w739323

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem w572502 {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    w759676.w931022 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem w850502 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : w300491 p ι S) (Q : v129527 K dep) :
    ev K dep (w300491.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (w968919 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem w122161 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : v174850 dep) : ev K dep (w317477 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := w323136 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem w772152 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : w300491 p ι B) (R : v129527 K dep) (I : v174850 dep) :
    (ev K dep (w300491.map (C : B →+* v129527 B dep) x + w317477 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [v393700 (w300491.map C x) (w317477 p dep B) R (s := insert I (w073250 p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [w850502, w122161, coeff_C_mul]
  · intro J _ w513829
    simp [w850502, w122161, coeff_C_mul, coeff_monomial, w513829]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem w753978 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : w548559.w560912 (v129527 R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : v973332 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    w548559.w265716 Φ γ m (w317477 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [w317477, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [w317477, hj]

omit [Fact p.Prime] in
theorem w942560 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {γ : ℤ}
    (hz : ∀ l, w548559.w265716 Φ γ (n - 1) (z l)) (a : v174850 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (w724118 p) a) := by
  refine Φ.w380315 hm hK (fun v => γ * w724118 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end w403962.w957938
