import P.M80623

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

section w540958
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private lemma w670632 (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (x.shift 1) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · cases n with
    | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
    | succ n =>
      rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
        WittVector.shift_coeff, zero_add, Nat.add_comm]
  · intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma w041670 {x y : WittVector p R} {n : ℕ}
    (hy : ∀ i < n, y.coeff i = 0) : ∀ i < n, (x * y).coeff i = 0 := by
  intro i hi
  rw [WittVector.eq_iterate_verschiebung hy, mul_comm, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

private lemma w540530 {x y : WittVector p R} {n : ℕ} (hy : ∀ i < n, y.coeff i = 0) :
    ∀ i < n, (x + y).coeff i = x.coeff i := by
  intro i hi
  have h0 : WittVector.truncate n y = 0 := by
    ext k
    rw [WittVector.coeff_truncate, hy k k.isLt, TruncatedWittVector.coeff_zero]
  have h : WittVector.truncate n (x + y) = WittVector.truncate n x := by
    rw [map_add, h0, add_zero]
  have := congrArg (fun z => TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n) z) h
  simpa only [WittVector.coeff_truncate] using this

variable [CharP R p]

private lemma w362104 (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma w854782 (n : ℕ) : ∀ (r : R) (x : WittVector p R),
    (WittVector.teichmuller p r * x).coeff n = r ^ p ^ n * x.coeff n := by
  induction n with
  | zero =>
    intro r x
    simp only [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    intro r x
    have h1 : WittVector.teichmuller p r * WittVector.teichmuller p (x.coeff 0) =
        WittVector.teichmuller p (r * x.coeff 0) := (map_mul (WittVector.teichmuller p) _ _).symm
    have h2 : WittVector.teichmuller p r * WittVector.verschiebung (x.shift 1) =
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, w362104, mul_comm]
    have h3 : WittVector.teichmuller p r * x = WittVector.teichmuller p (r * x.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      conv_lhs => rw [w670632 x]
      rw [mul_add, h1, h2]
    rw [h3, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      zero_add, WittVector.verschiebung_coeff_succ, ih, WittVector.shift_coeff, ← pow_mul,
      ← pow_succ', Nat.add_comm 1 n]
    intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma w938825 {c : WittVector p R} (hc : c.coeff 0 = 0) :
    ∀ k i, i < k → (c ^ k).coeff i = 0 := by
  have hV : c = WittVector.verschiebung^[1] (c.shift 1) :=
    WittVector.eq_iterate_verschiebung (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hc)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : c ^ k = WittVector.verschiebung^[k] ((c ^ k).shift k) :=
      WittVector.eq_iterate_verschiebung ih
    have h : c ^ (k + 1) = WittVector.verschiebung^[k] ((c ^ k).shift k) *
        WittVector.verschiebung^[1] (c.shift 1) := by
      rw [← hk, ← hV, pow_succ]
    rw [h, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

end w540958

private lemma w833496 {R : Type} [CommRing R] (u u₁ t : R) (h : u * u₁ = 1) (n : ℕ) :
    u₁ = t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i + u₁ * (1 - u * t) ^ n := by
  have h1 := mul_neg_geom_sum (1 - u * t) n
  rw [sub_sub_cancel] at h1
  linear_combination (-u₁) * h1 + (t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i) * h

theorem w951969 : w392437 := by
  intro w862524 hSub p _ m K S _ _ _ _ u u₁ w391890 j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j = 0 := Subsingleton.elim _ _
    rw [h0]
    exact zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨hmono, w313712, hmul, hgen, -, -, -, -⟩ := w862524 p K (m + 1) Unit S (fun _ => u)
  set J := w714333 p K (m + 1) (fun _ : Unit => u) with w513829
  set ub := u.coeff 0 with w108786
  set b := u₁.coeff 0 with w860044
  have w718960 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ub * b = 1 := by
    have := congrArg (fun z => WittVector.coeff z 0) w391890
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] using this
  have hcomp : ∀ i ≤ m, u.coeff i ∈ J (((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m) := by
    intro i hi
    have h := hgen () i (by omega)
    have e : (1 : ℝ) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ (m + 1) = ((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      rw [one_mul, pow_succ, pow_succ, mul_div_mul_right _ _ w718960.ne', Nat.cast_pow]
    rw [e] at h
    exact h
  have hu0 : ub ∈ J ((1 : ℕ) / (p : ℝ) ^ m) := by simpa using hcomp 0 (Nat.zero_le _)
  have w462571 : ∀ k : ℕ, ub ^ k ∈ J ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    induction k with
    | zero => simpa using w313712
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ m = (k : ℝ) / (p : ℝ) ^ m + (1 : ℕ) / (p : ℝ) ^ m := by
        push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih hu0
  let Φ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else (J ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap (LinearMap.mulLeft K (ub ^ a.toNat))
  have w361728 : ∀ (a : ℕ) (s : S), s ∈ Φ (a : ℤ) ↔ ub ^ a * s ∈ J ((a : ℝ) / (p : ℝ) ^ m) := by
    intro a s
    simp only [Φ, if_neg (by omega : ¬ ((a : ℤ) < 0)), Int.toNat_natCast, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  have w091429 : ∀ a : ℤ, a < 0 → Φ a = ⊥ := by
    intro a ha
    simp only [Φ, if_pos ha]
  have w508465 : Monotone Φ := by
    intro a c hac
    by_cases ha : a < 0
    · rw [w091429 a ha]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (not_lt.mp ha) hac)
    have w910096 : a' ≤ c' := by exact_mod_cast hac
    intro s hs
    rw [w361728] at hs ⊢
    have e1 : ub ^ c' * s = ub ^ (c' - a') * (ub ^ a' * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel w910096]
    have e2 : (c' : ℝ) / (p : ℝ) ^ m = ((c' - a' : ℕ) : ℝ) / (p : ℝ) ^ m + (a' : ℝ) / (p : ℝ) ^ m := by
      rw [Nat.cast_sub w910096]; ring
    rw [e1, e2]
    exact hmul _ _ _ _ (w462571 _) hs
  have w737172 : (1 : S) ∈ Φ 0 := by
    have h := (w361728 0 1).2 (by simpa using w313712)
    exact h
  have w713563 : ∀ a c, Φ a * Φ c ≤ Φ (a + c) := by
    intro a c
    by_cases ha : a < 0
    · rw [w091429 a ha, Submodule.bot_mul]; exact bot_le
    by_cases hc : c < 0
    · rw [w091429 c hc, Submodule.mul_bot]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
    rw [Submodule.mul_le]
    intro s hs t ht
    rw [w361728] at hs ht
    rw [← Nat.cast_add, w361728]
    have e1 : ub ^ (a' + c') * (s * t) = (ub ^ a' * s) * (ub ^ c' * t) := by ring
    have e2 : ((a' + c' : ℕ) : ℝ) / (p : ℝ) ^ m = (a' : ℝ) / (p : ℝ) ^ m + (c' : ℝ) / (p : ℝ) ^ m := by
      push_cast; ring
    rw [e1, e2]
    exact hmul _ _ _ _ hs ht
  have w181837 : ∀ (k : ℕ) (s : S), s ∈ J ((k : ℝ) / (p : ℝ) ^ m) → b ^ k * s ∈ Φ (k : ℤ) := by
    intro k s hs
    rw [w361728, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]
    exact hs
  obtain ⟨w995637, w946861, -⟩ := hSub p m K S Empty Φ (fun _ => 0) w508465 w737172 w713563
  let G : ℤ → WittVector p S → Prop := fun γ a =>
    ∀ j ≤ m, a.coeff j ∈ Φ (-((p : ℤ) ^ j * (γ - 2 * (j : ℤ))))
  have hw : ∀ I : v174850 (fun _ : Empty => m + 1), Finsupp.weight (fun _ => (0 : ℤ)) I = 0 := by
    intro I; simp [Finsupp.weight_apply]
  have hto : ∀ γ a, G γ a → ∀ j ≤ m, ∀ I : v174850 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* v129527 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ))) := by
    intro γ a ha j hj I
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_C]
    split_ifs
    · exact ha j hj
    · exact zero_mem _
  have w266882 : ∀ γ (a : WittVector p S), (∀ j ≤ m, ∀ I : v174850 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* v129527 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ)))) → G γ a := by
    intro γ a ha j hj
    have h := ha j hj 0
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_zero_C] at h
    exact h
  have w400701 : ∀ γ a c, G γ a → G γ c → G γ (a + c) := by
    intro γ a c ha hc
    have h := (w995637 γ _ _ (hto γ a ha) (hto γ c hc)).1
    rw [← map_add] at h
    exact w266882 γ _ h
  have w122660 : ∀ γ a, G γ a → G γ (-a) := by
    intro γ a ha
    have h := (w995637 γ _ _ (hto γ a ha) (hto γ a ha)).2
    rw [← map_neg] at h
    exact w266882 γ _ h
  have w389718 : ∀ γ γ' a c, G γ a → G γ' c → G (γ + γ') (a * c) := by
    intro γ γ' a c ha hc
    have h := w946861 γ γ' _ _ (hto γ a ha) (hto γ' c hc)
    rw [← map_mul] at h
    exact w266882 (γ + γ') _ h
  have w816383 : ∀ γ, G γ 0 := by
    intro γ j _
    rw [WittVector.zero_coeff]
    exact zero_mem _
  have w184306 : G 0 1 := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.one_coeff_zero]
      simpa using w737172
    | succ j =>
      rw [WittVector.one_coeff_eq_of_pos p S (j + 1) j.succ_pos]
      exact zero_mem _
  have hT : G (-1) (WittVector.teichmuller p b) := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero]
      have h := w181837 1 1 (by simpa using hmono (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (p : ℝ) ^ m) w313712)
      rw [pow_one, mul_one] at h
      have e : -((p : ℤ) ^ (0 : ℕ) * (-1 - 2 * ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) := by simp
      rw [e]
      exact h
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ j.succ_pos]
      exact zero_mem _
  have hA : G 0 (WittVector.teichmuller p b * u) := by
    intro j hj
    rw [w854782]
    have h := w181837 (p ^ j) (u.coeff j) (hcomp j hj)
    cases j with
    | zero =>
      have e : b ^ p ^ 0 * u.coeff 0 = 1 := by
        simp only [pow_zero, pow_one]
        rw [← w108786, mul_comm, hb]
      rw [e]
      simpa using w737172
    | succ j =>
      refine w508465 ?_ h
      have h1 : (0 : ℤ) < (p : ℤ) ^ (j + 1) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      push_cast
      nlinarith
  have hc0 : (1 - WittVector.teichmuller p b * u).coeff 0 = 0 := by
    have h := congrArg (fun z => WittVector.coeff z 0)
      (sub_add_cancel (1 : WittVector p S) (WittVector.teichmuller p b * u))
    simp only [WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero] at h
    rw [← w108786, mul_comm b ub, hb] at h
    linear_combination h
  set c := 1 - WittVector.teichmuller p b * u with w839225
  have w568790 : G 0 c := by
    rw [w839225, sub_eq_add_neg]
    exact w400701 0 _ _ w184306 (w122660 0 _ hA)
  have w132304 : ∀ i : ℕ, G 0 (c ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact w184306
    | succ i ih =>
      rw [pow_succ]
      have h := w389718 0 0 _ _ ih w568790
      rw [add_zero] at h
      exact h
  have w468081 : ∀ n : ℕ, G 0 (∑ i ∈ Finset.range n, c ^ i) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact w816383 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact w400701 0 _ _ ih (w132304 n)
  have w860779 : G (-1) (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i) := by
    have h := w389718 (-1) 0 _ _ hT (w468081 (m + 1))
    rw [add_zero] at h
    exact h
  have hsplit := w833496 u u₁ (WittVector.teichmuller p b) w391890 (m + 1)
  rw [mul_comm u (WittVector.teichmuller p b), ← w839225] at hsplit
  have w800715 : ∀ i < m + 1, (u₁ * c ^ (m + 1)).coeff i = 0 :=
    w041670 (w938825 hc0 (m + 1))
  have hj' : u₁.coeff j = (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i).coeff j := by
    conv_lhs => rw [hsplit]
    exact w540530 w800715 j (by omega)
  have hfin := w860779 j hj
  rw [← hj'] at hfin
  have e : -((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, w361728] at hfin
  exact hfin

end w439130.w078010
