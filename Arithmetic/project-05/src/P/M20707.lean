module
public import P.M11679
public import P.M50165
import P.M50559

@[expose] public section

namespace w000636

open NumberField IsDedekindDomain Module w351061 w387988 Polynomial

def w582947 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem w058768 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    w582947 c d k ≤ w582947 c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem w696124 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem w681164 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (w582947 c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have w081924 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (w081924.comp hB (Computable.const 1)) (Computable.const 0)
      (w081924.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have w347809 : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have w515378 : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp w347809 w347809) w347809)).of_eq fun p => by ring
  refine (w081924.comp (hmul.comp hS w515378) (Computable.const 1)).of_eq fun p => ?_
  simp only [w582947, w696124]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem w398225 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem w431697 (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem w989047 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem w149204 {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine w989047 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (w431697 v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    w989047 v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem w395667 {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : w894528 T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : w898727 T m (x - e) := by
  intro v w573381
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v w573381) (w398225 v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := w149204 v
      (fun i => w398225 v (hp i)) (w398225 v he)
      hpe (hd v w573381) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section w075803

private theorem w718574 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (g a) (∑ i ∈ s, g i)]

private theorem w229109 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := w602686 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem w596357 (f : F[X]) : 0 ≤ w155489 f :=
  Finset.sum_nonneg fun _ _ => w552000 _

private theorem w020156 (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ w155489 f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => w552000 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, w158926]
    exact w596357 f

private theorem w860093 {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (w578897 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + w155489 f) := by
  set H := w155489 f
  have hH := w596357 f
  have w178376 : ht ρ ≤ H + 1 := by
    linarith [w887298 hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (w718574 _ _).trans ?_
  have w220495 : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := w748277 (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [w428660, w773028] at h1
    have h2 := w748277 (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := w229109 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := w020156 f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' w178376 (w552000 ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum w220495).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w058584 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have w121855 : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right w058584 hH
  nlinarith

end w075803

section w817985

variable {F : Type} [Field F] [NumberField F]

private theorem w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem w897749 {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (w295639 : f.Monic) (w795580 : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (w295639.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem w563996 {lL w988597 h H₁ : ℝ} {n w635076 B : ℕ} (hn : n ≤ B) (hd : w635076 ≤ B)
    (hB : 1 ≤ B) (w194647 : 0 ≤ w988597) (w767044 : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (w424931 : lL ≤ n * w988597 + 2 * w635076 * (n : ℝ) ^ 2 * ((w635076 * n + 1) * h + 1)) :
    lL ≤ B * w988597 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (w635076 : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * w988597 ≤ B * w988597 := mul_le_mul_of_nonneg_right hn' w194647
  have h2 : 2 * w635076 * (n : ℝ) ^ 2 * ((w635076 * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have w808111 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) w808111
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem w594871 (w840653 : w926456) {c : ℕ → ℝ}
    (hc : ∀ D, w774831 D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (w295639 : f.Monic)
    (w795580 : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : w894528 S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + w155489 f + Real.log |(discr F : ℝ)| + w698540 S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := w155489 f with w736681
  set w627752 := Real.log |(discr F : ℝ)| with w970660
  set B := d * k ^ 2 with w332491
  have hH : 0 ≤ H := w596357 f
  have w743039 : 0 ≤ w627752 := w441119 F
  have w110546 : 1 ≤ d := Module.finrank_pos
  have w058584 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have w532320 : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, w139642, hn₁⟩ := w722197 (f := f) (by omega)
  have w728149 : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr w728149
  have w192123 : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, w795580, natDegree_X_sub_C]
  have w112245 : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, w824201, hn₂⟩ := w722197 (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with w420041
  have w371426 : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have w463963 : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have w713276 : E₁ ≠ e₂ := by
    intro h
    apply w112245
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have w548957 : IsIntegral ℤ E₁ := w897749 w295639 w532320 hint w371426
  have w140815 : IsIntegral ℤ e₂ := w897749 w295639 w532320 hint w463963
  have w149890 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have w718289 : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have w938310 : finrank F L₁ ≤ k := w795580 ▸ hn₁
  have w406598 : finrank L₁ L ≤ k := by omega
  have w959840 : finrank ℚ L₁ ≤ B := by
    rw [w149890, w332491]; exact Nat.mul_le_mul_left d (w938310.trans w058584)
  have w634891 : finrank ℚ L ≤ B := by
    rw [w718289, w149890, w332491, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d w938310) w406598
  have hH₁ : 1 ≤ H + 1 := by linarith
  have w848016 : ht e₁ ≤ H + 1 := by
    linarith [w887298 w295639 he₁, Real.log_two_lt_d9]
  have w992126 : ht E₁ ≤ H + 1 := by
    linarith [w887298 w295639 w371426, Real.log_two_lt_d9]
  have w997277 : ht e₂ ≤ H + 1 := by
    linarith [w887298 w295639 w463963, Real.log_two_lt_d9]
  have w369213 : Real.log |(discr L₁ : ℝ)| ≤ B * w627752 + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    w563996 (w938310.trans (w058584.trans (Nat.le_mul_of_pos_left _ w110546)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 w743039 (w552000 _) w848016 hH₁
      (w840653 F L₁ e₁ w139642)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    w563996 (w406598.trans (w058584.trans (Nat.le_mul_of_pos_left _ w110546))) w959840 hB1
      (w441119 L₁) (w552000 _) w997277 hH₁ (w840653 L₁ L e₂ w824201)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero w371426
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero w463963
  set T := w222682 L S ∪ (w241348 d₁ ∪ w241348 d₂) with hT
  have w600426 : w698540 T ≤ w698540 S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (w079263 (w222682 L S) (w241348 d₁ ∪ w241348 d₂)).trans
      (add_le_add (w436699 S) ((w079263 _ _).trans
        (add_le_add (w790976 d₁) (w790976 d₂))))
    linarith
  have w946994 := w860093 w295639 w795580 (by omega) w371426
  have w386917 := w860093 w295639 w795580 (by omega) w463963
  set p := f.map (algebraMap F L)
  have w458778 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : w894528 T (algebraMap F L x) := fun v w573381 =>
    w894528.v790204 hx v fun h => w573381 (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have w121420 : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ w241348 z, v.valuation L z = 1 :=
    fun hz v w573381 => not_not.mp fun h => w573381 ((w172054 hz).mpr h)
  have w769165 : w898727 T m (algebraMap F L x - E₁) :=
    w395667 w458778 w548957 (by rw [eval_map_algebraMap, w371426])
      (fun v w573381 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => w573381 (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL w121420
  have w744643 : w898727 T m (algebraMap F L x - e₂) :=
    w395667 w458778 w140815 (by rw [eval_map_algebraMap, w463963])
      (fun v w573381 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => w573381 (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL w121420
  have w288221 : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at w121420
    exact hyL (pow_eq_zero_iff'.mp w121420).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm w548957 w140815 w713276 hxL
    (w288221 w371426) (w288221 w463963) w769165 w744643
  rw [w428660] at htwo
  refine ⟨finrank ℚ L, w634891, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + w698540 T
  have w307765 : 0 ≤ Q := by
    have := w875128 T
    have := w441119 L
    have := w552000 E₁
    have := w552000 e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w053627 : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ w110546
    exact_mod_cast this
  have w347809 : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have w601655 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have w349498 : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := w875128 S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + w627752 + w698540 S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * w627752 + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left w369213 (by positivity)
    have h2 : (B : ℝ) ^ 2 * w627752 ≤ B ^ 6 * w627752 := mul_le_mul_of_nonneg_right w601655 w743039
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right w349498 (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (w053627.trans w347809) (by linarith)
    have h5 : w698540 S ≤ B ^ 6 * w698540 S := le_mul_of_one_le_left hN (hB'.trans w347809)
    have w911673 : (1 : ℝ) ≤ B ^ 6 := hB'.trans w347809
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) w307765
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end w817985

theorem w989508 {c : ℕ → ℕ} (hc : w632994 c) :
    w610869 (w582947 c) := by
  intro d k hk F _ _ hF f w295639 w795580 hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, w774831 D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with w332491
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with w890153
  have hconst : ((w582947 c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [w582947, w890153, w332491]
    push_cast
    ring
  rw [hconst]
  set R := 1 + w155489 f + Real.log |(discr F : ℝ)| + w698540 S
  have hR : 1 ≤ R := by
    have := w596357 f
    have := w441119 F
    have := w875128 S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have w432456 : aeval x f = 0 := by
      have w078760 : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := w887298 (L := F) w295639 w432456
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, w441119 F, w875128 S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := w594871 w887091 (c := fun j => ((c j : ℕ) : ℝ)) hc' hk w295639
      w795580 hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have w643909 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have w687945 : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right w643909 w687945
      _ ≤ _ := by nlinarith

end w000636
