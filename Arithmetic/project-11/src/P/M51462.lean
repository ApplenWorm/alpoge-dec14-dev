import P.M42929
import P.M28137
import P.M44118
import P.M81211
import Q.M31110

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w319913 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : w548559.w265716 Φ 0 m (WittVector.map (C : K →+* v129527 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem w008981 (m : ℕ) (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (w317477 p (fun _ : ι => m + 1) K l) :=
  (w278581 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).v712382 (by simp)

private theorem w433993 {m : ℕ} {P : v129527 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ w271546 p (fun _ : ι => m + 1) K 1 γ := by
  have h := w270500.w957321 (p := p) (fun _ => le_rfl) hP
  simp only [w270500.w263582] at h
  exact w606670.2 fun a ha => (w606670.1 h a ha).trans hx

private theorem w603680 {m l : ℕ} {P : v129527 K fun _ : ι => m + 1}
    (hP : P ∈ w271546 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine w548559.w731466.2 fun a ha => ?_
  rw [w548559.w891024, one_mul]
  have h1 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [w270500.w263582] at h1
  have h2 : v957260 p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := w606670.1 hP a ha
  have h4 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc v957260 p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem w872616 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : w300491 p ι (v129527 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, w548559.w265716 (w100584 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : v129527 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ w271546 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ w271546 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (w100584 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : v973332 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine w548559.w560912.w380315 _ w270500.w994173 (fun c' => w270500.w475253 c')
      (fun v : v973332 (fun _ : ι => m + 1) => (c : ℤ) * (w544844 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (w544844 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [w544844]
      rw [hw]
      exact h
    · have h1 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [w270500.w263582] at h1
      have h2 : v957260 p 1 a ≤ γ := w606670.1 hQ a ha
      have h3 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have w911673 : Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) =>
          (c : ℤ) * (w544844 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [w911673]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine w433993 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem w071190 {κ : Type} {dep : κ → ℕ} (b : v174850 dep) (x : K) :
    monomial b x ∈ w271546 p dep K 1 (v957260 p 1 b) :=
  w606670.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem w285005 {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → v129527 K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ w271546 p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ w271546 p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine w606670.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : v174850 fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact w294710 (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end w206673

section w289150
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def w057773 (m : ℕ) (l : ι) : v973332 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem w052183 (m : ℕ) (l : ι) (e : ℕ) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      w271546 p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (w317477 p (fun _ : ι => m + 1) K l).coeff 0 =
      X (w057773 m l) by simp [w317477, w057773], X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [w269440, w057773, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem w439215 (r m : ℕ) (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (w988884 p r m (w317477 p (fun _ : ι => m + 1) K l)) := by
  have hU := w008981 (p := p) (K := K) m l
  have ht : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((w317477 p (fun _ : ι => m + 1) K l).coeff 0)) :=
    w548559.w265716.w742607 (by simpa using hU 0 (Nat.zero_le m))
  have hs : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (w317477 p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((w317477 p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.v480196
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (v129527 K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* v129527 K fun _ : ι => m + 1))]
    exact w319913 _ (fun c => w548559.w789809 _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).v712382 (by rw [Nat.cast_sub hi']; ring)

private theorem w710773 [CharP K p] (hS : w551268) {m r : ℕ} (w670618 : m ≤ r) (l : ι)
    (W : WittVector p (v129527 K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (w317477 p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (w317477 p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (w988884 p r m (w317477 p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (v129527 K fun _ : ι => m + 1) r m w670618 (w317477 p (fun _ : ι => m + 1) K l)
  have ht := w548559.w763967.2 h
  have ht' : WittVector.truncate (m + 1) (w317477 p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((w317477 p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (w988884 p r m (w317477 p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [w548559.w763967.1 ht' j hj, w548559.w704070, ← pow_mul]

private theorem w763612 [CharP K p] (hS : w551268) {N m r : ℕ} (w670618 : m ≤ r)
    (u : Fin N → ι)
    (W : w300491 p (Fin N) (v129527 K fun _ : ι => m + 1)) (a : v174850 fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => w317477 p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * w731930 p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => w988884 p r m (w317477 p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show w731930 p (0 : v174850 fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : v129527 K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have w895881 : ∀ k, w731930 p (a + b) k = w731930 p a k + w731930 p b k := fun k => map_add _ _ _
    have w728137 : ∏ k, (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * w731930 p (a + b) k) =
        (∏ k, (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * w731930 p a k)) *
          ∏ k, (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * w731930 p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [w895881 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, w728137]
    ring
  | single v e =>
    have w895881 : ∀ k, w731930 p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [w731930, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, w695311, w695311]
    try beta_reduce
    rw [w710773 p hS w670618 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [w895881, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), w895881, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem w387387 {N m c : ℕ} {Q : v129527 K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ w360719 p (fun _ : Fin N => m + 1) K (w502878 {k}) c) {a : v174850 fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ w731930 p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := w910113.1 hQ a ha
  rw [w723958, Finset.sum_eq_single k (fun l _ hl => by simp [w502878, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [w502878, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ w731930 p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ w731930 p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ w731930 p a k := by push_cast; linarith
  exact_mod_cast h4
end w289150

theorem w899092 : w044932 := by
  unfold w044932 w185718
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ w670618 hW w900559 w894379
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have w639332 : ∀ k, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (w988884 p r m (w317477 p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((w439215 p r m (u k)).mul (fun l hl =>
        w603680 (hW k l (Nat.lt_succ_of_le hl)))).v712382
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (w731930 p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => w988884 p r m (w317477 p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have w795580 : v957260 p 1 a ≤ γ := w606670.1 w900559 a ha
    have w579870 : 0 ≤ v957260 p 1 a := w073840 (fun _ => zero_le_one) a
    have hmem := w294710
      (w285005 Finset.univ (fun k => (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (w731930 p a k - p ^ m * c))
        (fun k => (((r - m) * (w731930 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => w052183 p m (u k) _))
      (w872616 _ (m + 1) w639332 (w071190 (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (w731930 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * v957260 p 1 a := by
      rw [w723958]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (w731930 p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * w731930 p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (w731930 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * w731930 p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((w731930 p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub w670618
    have h5 : ((r : ℝ) + 1) * v957260 p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left w795580 (by positivity)
    refine w606670.2 fun b hb => (w606670.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, w579870]
  · have hmono : ∀ a : v174850 fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : v129527 K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, w763612 p hS w670618 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show w199037 p (fun _ : ι => m + 1) K (X (u k)) =
        (w317477 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [w199037, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (w387387 p k (w894379 k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end w403962.w560503.w338905
