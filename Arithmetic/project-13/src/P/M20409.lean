import P.M23488
import P.M44118
import P.M14500

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396.w664320
open w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

theorem w630639 {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R]
    [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem w764880 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem w166256 (a : v174850 fun _ : ι => n) : 0 ≤ v957260 p 1 a :=
  w073840 (fun _ => zero_le_one) a

theorem w612391 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem w863894 (hn : 0 < n) {m : v174850 fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * v957260 p 1 m := by
  obtain ⟨v, w573381⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 w573381)
  have hs : v957260 p 1 (Finsupp.single v 1 : v174850 fun _ : ι => n) =
      (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [v957260, Finsupp.weight_single, w269440]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, w763942, hs, mul_add, w612391 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * v957260 p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (w166256 _)
  linarith

theorem w627578 [CharP K p] (hn : 0 < n) (Z : v129527 K fun _ : ι => n)
    {J : v174850 fun _ : ι => n}
    (w513829 : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ v957260 p 1 J := by
  rw [w258541, map_pow] at h
  obtain ⟨m, rfl⟩ := w630639 (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact w513829 (smul_zero _)
  have e : v957260 p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * v957260 p 1 m := by
    rw [v957260, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact w863894 hn hm

theorem w539898 {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => n) K 1 γ ≤ w271546 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w887789 {σ : Type} (φ : WittVector p K →+* v129527 K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ w271546 p (fun _ : ι => n) K 1 0) (x : σ → v129527 K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ w271546 p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ w271546 p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have w728137 : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ w271546 p (fun _ : ι => n) K 1
      (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact w294710 (w539713 (hx i) (s i)) ih
  refine w539898 ?_ (w294710 (hφ (F.coeff s)) (w728137 s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem w905161 [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (w092630 p K (w317477 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ w271546 p
        (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (w317477 p (fun _ : ι => n) K l) ∈
      w271546 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine w606670.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (w317477 p (fun _ : ι => n) K l) =
        (w317477 p (fun _ : ι => n) K l).coeff 0 from rfl,
      w711854.w181528 (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [v957260, Finsupp.weight_single]
    simp [w269440, w711854.v538665]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (v129527 K fun _ : ι => n)))) a ∈
      w271546 p (fun _ : ι => n) K 1 0 := fun a => by
    refine w606670.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (v129527 K fun _ : ι => n),
        WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff,
          coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [v957260]
    · exact absurd rfl hm
  have hF' := w887789 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine w539898 ?_ (w539713 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, w612391 hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem w413573 {N : Submodule K (v129527 K fun _ : ι => n)} {x y : v129527 K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * w271546 p (fun _ : ι => n) K 1 γ) (hy : y ∈ w271546 p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * w271546 p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact w764880 le_rfl (Submodule.mul_le.2 fun a ha b hb => w294710 ha hb) h

theorem w007184 {s t x : v129527 K fun _ : ι => n}
    {M : Submodule K (v129527 K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem w458750 {y : v129527 K fun _ : ι => n} {γ : ℝ} (hy : y ∈ w271546 p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : v129527 K fun _ : ι => n)} * w271546 p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : v129527 K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem w407040 {s t : v129527 K fun _ : ι => n} {γ δ : ℝ}
    (ht : t ∈ w271546 p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * w271546 p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * w271546 p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact w764880 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    w294710 ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : v129527 K fun _ : ι => n} {c : ℕ}

theorem w402816 (hg : g ∈ w271546 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : v174850 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ v957260 p 1 J) :
    ∀ (N k : ℕ) (I : v174850 fun _ : ι => n), k ≤ N → v957260 p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * w271546 p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : v129527 K fun _ : ι => n) ∈ w271546 p (fun _ : ι => n) K 1 0 := by simpa using w539713 hg 0
    exact w458750 (w539898 (sub_le_self _ (w166256 I)) (w780248 I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', w079083]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have w795580 : v957260 p 1 I = v957260 p 1 q.1 + v957260 p 1 q.2 := by rw [← hq, w763942]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, w379477, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := w007184     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine w458750         (w539898 ?_ (w294710 hg (w780248 I (w539713 hg N))))
        have := w166256        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := w166256 (p := p) q.2
        have w578897 : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : v957260 p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub w578897, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := w413573 h4 (w780248 q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - v957260 p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub w578897, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact w764880 le_rfl (w539898 hle) h5

theorem w935292 (hg : g ∈ w271546 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : v174850 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ v957260 p 1 J) (a e : ℕ) (b : ℝ)
    {A : v129527 K fun _ : ι => n} (hA : A ∈ w271546 p (fun _ : ι => n) K 1 b) (I : v174850 fun _ : ι => n)
    (hI : v957260 p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * w271546 p (fun _ : ι => n) K 1
        (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (w166256 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [w079083]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have w795580 : v957260 p 1 I = v957260 p 1 q.1 + v957260 p 1 q.2 := by rw [← hq, w763942]
  have h0 := w166256 (p := p) q.2
  have w094685 : v957260 p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := w402816 hg hD (a + (k + 1)) k q.1 (by omega) w094685
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := w413573 (w407040 hg h1) (w780248 q.2 hA)
  refine w764880 le_rfl (w539898 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem w157381 (hg : g ∈ w271546 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : v174850 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ v957260 p 1 J)
    (A : v129527 K fun _ : ι => n) :
    ∀ (e : ℕ) (I : v174850 fun _ : ι => n), v957260 p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K
          {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (g * A)} *
        w271546 p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact w166256 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := w079083 (p := p) I g A
    have hmem : ((0 : v174850 fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [w379477, Module.End.one_apply] at key
    have w220781 := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, w220781, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩))
            (w539898 ?_ (w539713 hg e))
      push_cast
      nlinarith
    · obtain ⟨w713276, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have w795580 : v957260 p 1 I = v957260 p 1 q.1 + v957260 p 1 q.2 := by rw [← hq, w763942]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply w713276
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine w764880 le_rfl (w539898 ?_)
          (w413573 (w764880 h5 le_rfl h4) (w780248 q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end w439130.w966260.w279396.w664320

open w439130.w966260.w279396.w664320 w357961.w560388.w846893 in
theorem w439130.w966260.w279396.w399236 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    w439130.w966260.v542217.w425830 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ w271546 p (fun _ : ι => n) K 1 c := w905161 hn F hF
  have hD : ∀ J : v174850 fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ v957260 p 1 J :=
    fun J w513829 h => w627578 hn _ w513829 h
  refine ⟨?_, fun a b hA => w935292 hg hD a e b hA I hI⟩
  have h := w157381 hg hD A e I hI
  rwa [← Nat.cast_mul] at h
