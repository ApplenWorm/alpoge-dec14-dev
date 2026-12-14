import Mathlib
import P.M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w823646

section w976446

variable {K : Type} [Field K]

noncomputable def w868687 (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem w083387 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (w868687 v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [w868687, ← hn, WithTop.untopD_coe]

theorem w894791 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w868687 v (x * y) = w868687 v x + w868687 v y := by
  have h := v.map_mul x y
  rw [w083387 v hx, w083387 v hy, w083387 v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem w157020 (v : AddValuation K (WithTop ℤ)) : w868687 v 1 = 0 := by
  have h := w083387 v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem w391283 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    w868687 v x⁻¹ = - w868687 v x := by
  have h := w894791 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w157020] at h
  omega

theorem w251919 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    w868687 v (x ^ n) = n * w868687 v x := by
  induction n with
  | zero => simp [w157020]
  | succ n ih =>
    rw [pow_succ, w894791 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w591904 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w868687 v (x / y) = w868687 v x - w868687 v y := by
  rw [div_eq_mul_inv, w894791 v hx (inv_ne_zero hy), w391283 v hy]
  ring

theorem w994083 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ w868687 v (x + y) = w868687 v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [w083387 v hxy, w083387 v hx] at e
  exact_mod_cast e

theorem w078926 (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ w868687 v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := w083387 v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem w305131 (v1 v2 : AddValuation K (WithTop ℤ)) (w553975 w358770 : K) (h1 : v1 w553975 = 1)
    (h2 : v2 w358770 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨w237831, e1⟩ := w078926 v1 h1
  obtain ⟨w790510, e2⟩ := w078926 v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ w868687 v2 a → 0 ≤ w868687 v1 a := by
    intro a ha h
    have := H a (by rw [w083387 v2 ha]; exact_mod_cast h)
    rw [w083387 v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < w868687 v1 a → 0 < w868687 v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [w391283 v2 ha]; omega)
    rw [w391283 v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → w868687 v2 y = 0 → w868687 v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [w391283 v2 hy]; omega)
    rw [w391283 v1 hy] at a2
    omega
  have hπi : w358770⁻¹ ≠ 0 := inv_ne_zero w790510
  have hr : 0 < w868687 v2 w553975 := P w553975 w237831 (by omega)
  have hs : 1 ≤ w868687 v1 w358770 := by
    have h0 : 0 ≤ w868687 v1 w358770 := H' w358770 w790510 (by omega)
    by_contra hc
    have hz : w868687 v1 w358770 = 0 := by omega
    have hx0 : w553975 * w358770⁻¹ ^ ((w868687 v2 w553975).toNat + 1) ≠ 0 := mul_ne_zero w237831 (pow_ne_zero _ hπi)
    have hpos : 0 < w868687 v1 (w553975 * w358770⁻¹ ^ ((w868687 v2 w553975).toNat + 1)) := by
      rw [w894791 v1 w237831 (pow_ne_zero _ hπi), w251919 v1 hπi, w391283 v1 w790510, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [w894791 v2 w237831 (pow_ne_zero _ hπi), w251919 v2 hπi, w391283 v2 w790510, e2] at h3
    have h4 : ((w868687 v2 w553975).toNat : ℤ) = w868687 v2 w553975 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → w868687 v1 x = w868687 v2 x * w868687 v1 w358770 := by
    intro x hx
    rcases le_or_gt 0 (w868687 v2 x) with hk | hk
    · have hy : x * w358770⁻¹ ^ (w868687 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((w868687 v2 x).toNat : ℤ) = w868687 v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [w894791 v2 hx (pow_ne_zero _ hπi), w251919 v2 hπi, w391283 v2 w790510, e2, h4]; ring)
      rw [w894791 v1 hx (pow_ne_zero _ hπi), w251919 v1 hπi, w391283 v1 w790510, h4] at this
      linarith
    · have hy : x * w358770 ^ (-w868687 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ w790510)
      have h4 : ((-w868687 v2 x).toNat : ℤ) = -w868687 v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [w894791 v2 hx (pow_ne_zero _ w790510), w251919 v2 w790510, e2, h4]; ring)
      rw [w894791 v1 hx (pow_ne_zero _ w790510), w251919 v1 w790510, h4] at this
      linarith
  have hs1 : w868687 v1 w358770 = 1 := by
    have := key w553975 w237831
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [w083387 v1 hx, w083387 v2 hx, key x hx, hs1, mul_one]

theorem w034299 (v1 v2 : AddValuation K (WithTop ℤ)) (w553975 w358770 : K) (h1 : v1 w553975 = 1)
    (h2 : v2 w358770 = 1) (w713276 : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ w868687 v1 x < 0 ∧ 0 < w868687 v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact w713276 (w305131 v1 v2 w553975 w358770 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact w713276 (w305131 v2 v1 w358770 w553975 h2 h1 hc).symm
  obtain ⟨a, w158765, w350689⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at w350689
  have w055743 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [w083387 v2 ha0] at w158765
  rw [w083387 v1 ha0] at w350689
  rw [w083387 v1 w055743] at hb1
  rw [w083387 v2 w055743] at hb2
  norm_cast at w158765 w350689 hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 w055743, ?_, ?_⟩ <;> rw [w591904 _ ha0 w055743] <;> omega

theorem w435568 {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ w868687 (nu j) x < 0 ∧ ∀ i ∈ S, 0 < w868687 (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := w078926 (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [w391283 _ hp, e]
    norm_num
  | insert k S w302204 ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, w055743, hbj, w051119⟩ :=
      w034299 (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |w868687 (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -w868687 (nu i) b < n := by
      intro i hi
      have h1 : |w868687 (nu i) b| ≤ ∑ i ∈ S, |w868687 (nu i) b| :=
        Finset.single_le_sum (f := fun i => |w868687 (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |w868687 (nu i) b|) ≤ ((∑ i ∈ S, |w868687 (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (w868687 (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ w868687 (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han w055743, ?_, ?_⟩
      · rw [w894791 _ han w055743, w251919 _ ha0]
        nlinarith
      · intro i hi
        rw [w894791 _ han w055743, w251919 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have w641148 : ∀ i, w868687 (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ w868687 (nu i) (a ^ n + 1) = n * w868687 (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, w083387 _ han, w251919 _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * w868687 (nu i) a < 0)
        obtain ⟨h1, h2⟩ := w994083 (nu i) han hlt
        exact ⟨h1, by rw [h2, w251919 _ ha0]⟩
      have small : ∀ i ∈ S, w868687 (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, w083387 _ han, w251919 _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * w868687 (nu i) a)
        obtain ⟨_, h2⟩ := w994083 (nu i) one_ne_zero hlt
        rw [add_comm, h2, w157020]
      obtain ⟨w579870, hdj⟩ := w641148 j haj
      have hdk := (w641148 k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han w055743) w579870, ?_, ?_⟩
      · rw [w591904 _ (mul_ne_zero han w055743) w579870, w894791 _ han w055743, w251919 _ ha0, hdj]
        linarith
      · intro i hi
        rw [w591904 _ (mul_ne_zero han w055743) w579870, w894791 _ han w055743, w251919 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end w976446

end w733392.X.w823646

namespace w733392.X.w823646

section Poly

open Polynomial

variable {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K]

theorem w873623 (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : w927159, c ≠ 0 → v (algebraMap w927159 K c) = 0) (hs : 0 ≤ v σ) (p : w927159[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem w471426 (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : w927159, c ≠ 0 → v (algebraMap w927159 K c) = 0) (hs : 0 ≤ v σ) {q f : w927159[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (w873623 σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (w873623 σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (w873623 σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem w952319 {σ : K} (w592256 : Transcendental w927159 σ) {p : w927159[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp w592256 p h)

theorem w370569 (σ : K) (w592256 : Transcendental w927159 σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : w927159, c ≠ 0 → v (algebraMap w927159 K c) = 0) (hs : 0 ≤ v σ) {q : w927159[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : w927159[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : w868687 v (aeval σ (q ^ n * f1)) = n * w868687 v (aeval σ q) := by
  have w190203 := w952319 w592256 hq.ne_zero
  have w029106 := w952319 w592256 hf1
  rw [map_mul, map_pow, w894791 v (pow_ne_zero _ w190203) w029106, w251919 v w190203]
  have h := w471426 σ v h0 hs hq hqv hnd
  rw [w083387 v w029106] at h
  have h' : w868687 v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem w153098 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < w868687 v x := by
  rw [w083387 v hx] at h
  exact_mod_cast h

theorem w932431 (σ : K) (w592256 : Transcendental w927159 σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (w254759 : ∀ c : w927159, c ≠ 0 → v1 (algebraMap w927159 K c) = 0) (hs1 : 0 ≤ v1 σ)
    (w574193 : ∀ c : w927159, c ≠ 0 → v2 (algebraMap w927159 K c) = 0) (w344415 : 0 ≤ v2 σ) {q : w927159[X]}
    (hq : Irreducible q) (w094685 : 0 < v1 (aeval σ q)) (w423175 : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin w927159 {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := w927159) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, w718680, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have w497691 : s1 ≠ 0 := by rintro rfl; exact w718680 (dvd_zero _)
  have hR := w952319 w592256 hr
  have hS := w952319 w592256 hs
  have w190203 := w952319 w592256 hq.ne_zero
  have e1 := w153098 v1 w190203 w094685
  have e2 := w153098 v2 w190203 w423175
  rw [w083387 v1 (div_ne_zero hR hS), w591904 v1 hR hS,
    w370569 σ w592256 v1 w254759 hs1 hq w094685 a hr1 hra,
    w370569 σ w592256 v1 w254759 hs1 hq w094685 b w497691 w718680] at h
  rw [w083387 v2 (div_ne_zero hR hS), w591904 v2 hR hS,
    w370569 σ w592256 v2 w574193 w344415 hq w423175 a hr1 hra,
    w370569 σ w592256 v2 w574193 w344415 hq w423175 b w497691 w718680]
  have h' : (0 : ℤ) ≤ a * w868687 v1 (aeval σ q) - b * w868687 v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * w868687 v2 (aeval σ q) - b * w868687 v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end w733392.X.w823646

namespace w733392.X.w823646

section Count

open Polynomial

variable {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K]

theorem w431342 (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset w927159[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem w610219 (σ : K) (w592256 : Transcendental w927159 σ)
    [FiniteDimensional (IntermediateField.adjoin w927159 {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, w733392.G.w932045 (κ := w927159) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : w927159[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin w927159 {σ}) K := by
  classical
  set L := IntermediateField.adjoin w927159 {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ w868687 (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < w868687 (nu i) x :=
    fun j => w435568 nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨w271445, w352767, w159613⟩ := Finset.exists_min_image T (fun i => w868687 (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have w175895 : g w271445 ≠ 0 := (Finset.mem_filter.mp w352767).2
    have w531954 : (g w271445 : K) ≠ 0 := by simpa using w175895
    have w639332 : ∀ i : G, 0 ≤ nu w271445.1 ((g i : K) / (g w271445 : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have w161055 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := w159613 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g w271445 : K)) := by
        rw [w083387 _ (div_ne_zero w161055 w531954), w591904 _ w161055 w531954]
        exact_mod_cast sub_nonneg.mpr hmi
      exact w932431 σ w592256 (nu j.1) (nu w271445.1) (hP j.1).1 (hP j.1).2.1 (hP w271445.1).1
        (hP w271445.1).2.1 hq (hG j.1 j.2) (hG w271445.1 w271445.2) (L.div_mem (g i).2 (g w271445).2) h1
    have w022392 : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g w271445 : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g w271445 : K)) * x i.1
          = (g w271445 : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [w022392, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w271445), div_self w531954, one_mul] at hsum
    have hneg : nu w271445.1 (x w271445.1) < 0 := by
      rw [w083387 _ (hx0 w271445.1)]
      exact_mod_cast hxj w271445.1
    have hlt : nu w271445.1 (x w271445.1) <
        nu w271445.1 (∑ i ∈ Finset.univ.erase w271445, ((g i : K) / (g w271445 : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 w271445.1))
      intro i hi
      have hij : i.1 ≠ w271445.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu w271445.1 (x i.1) := by
        rw [w083387 _ (hx0 i.1)]
        exact_mod_cast hxi i.1 w271445.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu w271445.1 (x w271445.1) < 0 := hneg
        _ < nu w271445.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (w639332 i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 w271445.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem w027209 : w733392.X.w789793 := by
  intro w927159 K _ _ _ _ σ w592256 hfin N ρ w225860 hN w795580 hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (w873623 σ (nu j) (hP j).1 (hP j).2.1 q)
    have w728137 := w431342 σ (nu j) _ hz
    obtain ⟨r, hr, w050874⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : w927159[X])) = 0 := by
      rw [← w050874, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, w728137, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f w860469 w617967 using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => w860469 j)
  have w709065 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (w610219 σ w592256 nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact w617967 j
  have w236722 : T.card ≤ w225860 := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ w795580)
    have w237745 : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [w237745]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ w709065
    _ ≤ w225860 * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ w236722

end Count

end w733392.X.w823646

namespace w733392.X

theorem w242163 : w789793 := w823646.w027209

end w733392.X
