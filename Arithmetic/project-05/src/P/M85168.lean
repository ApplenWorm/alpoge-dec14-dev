module

public import P.M11159
public import P.M85497
public import P.M51808
public import P.M49596
public import P.M38485
import P.M73820
import P.M77053
import P.M80872

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w418842 (e H : ℕ) : ℕ := e * (w813098 e H + 1)

def w423874 (e H : ℕ) : ℕ := 2 * (((w813098 e H + 1) * (2 * H) ^ w813098 e H) ^ e) ^ 2

def w293370 (e H n : ℕ) : ℕ := (n + 1) * (w418842 e H + 1)

def w717333 (e H _n : ℕ) : ℕ :=
  (e + 2) * w558655 (w418842 e H) (w423874 e H) + w423874 e H * (H * w429007 e H) ^ e + 1

private theorem w664831 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w732755 : Primrec₂ w418842 :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (w539480.comp Primrec.fst Primrec.snd)) :)

private theorem w798338 : Primrec₂ w423874 := by
  have hS : Primrec fun p : ℕ × ℕ => w813098 p.1 p.2 := w539480.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (w813098 p.1 p.2 + 1) * (2 * p.2) ^ w813098 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (w664831.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (w664831.comp (w664831.comp hb Primrec.fst) (Primrec.const 2))

theorem w427458 : Primrec (fun t : ℕ × ℕ × ℕ => w293370 t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => w418842 t.1 t.2.1 :=
    w732755.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem w385175 : Primrec (fun t : ℕ × ℕ × ℕ => w717333 t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => w423874 t.1 t.2.1 := w798338.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => w558655 (w418842 t.1 t.2.1) (w423874 t.1 t.2.1) :=
    w718374.comp (w732755.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * w429007 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (w594104.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (w664831.comp hQ Primrec.fst)))

private theorem w337037 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ w372658 f x := by
  unfold w372658
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem w687762 : w367886 (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem w367886.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : w367886 P e H) (hQ : w367886 Q e' H') :
    w367886 (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, w701725, hz⟩ := hP
  obtain ⟨m', hm', w465709, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul w701725 w465709
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem w367886.pow' {P : ℚ[X]} {e H : ℕ} (hP : w367886 P e H) (k : ℕ) :
    w367886 (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, w701725, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (w701725.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem w367886.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : w367886 P e H) (hQ : w367886 Q e H') :
    w367886 (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, w701725, hz⟩ := hP
  obtain ⟨m', hm', w465709, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.v338785 (m' : ℤ)).v121055 (hz'.v338785 (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem w367886.w453232 {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, w367886 (P i) D K) :
    w367886 (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using w687762
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem w572548 {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (w522544 : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (w137697 : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have w759487 : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have w681963 : e = r + 1 - m := by linarith
    subst w681963
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg w522544.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem w438440 {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, w367886 (X - Polynomial.C i) 1 H)
    (hcs : w367886 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : w643302 F (1 / ((w293370 e H n : ℝ) + 1)) B) :
    w958199 F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + w717333 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with w059655
  have w795580 : f.natDegree = l.card := by
    rw [w059655, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with w657258
  have hε : 0 < ε := by positivity
  have w522544 : (0 : ℝ) ≤ 1 / ((w293370 e H n : ℝ) + 1) := by positivity
  have w203211 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := w418842 e H with w105040
  set S := w813098 e H with hS
  set w784683 := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set w230289 := w558655 Dg (w423874 e H) with w050874
  set Q := w429007 e H with hQ
  have hK2 : w423874 e H = 2 * w784683 * w784683 := by rw [hKA, hS]; unfold w423874; ring
  have hsC : (w717333 e H n : ℝ) = ((e : ℝ) + 2) * w230289 + (w423874 e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold w717333
    push_cast
    ring
  have w854885 : (0 : ℝ) ≤ w230289 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := w291459 F _ B w522544 hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (w552000 x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * w230289 + (w423874 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [w795580, hsC]
    linarith [w337037 f x]
  · have w119855 : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, w701725, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have w029106 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at w795580; omega
    obtain ⟨a, d, hdisj, w914978, w713276, w744559, w354342⟩ := w218895 hn2 hle hs
    have w565715 : 1 ≤ w784683 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        w367886 (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg w784683 := by
      intro k hk
      have w728137 := w367886.w453232 (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine w728137.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [w105040]; unfold w418842; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have w671926 := hfac a fun i hi => by have := w354342 i hi; omega
    have hD0 := hfac d fun i hi => by have := w354342 i hi; omega
    have w845739 : w367886 E Dg (w423874 e H) := by rw [hK2]; exact w671926.sub' hD0
    have w182131 : w784683 ≤ w423874 e H := by rw [hK2]; nlinarith
    have hAs := w671926.mono le_rfl w182131
    have hDs := hD0.mono le_rfl w182131
    have w313416 : w367886 (1 : ℚ[X]) Dg (w423874 e H) := w687762.mono (Nat.zero_le _) (by omega)
    have w551013 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := w671926
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have w701250 : E ≠ 0 := sub_ne_zero.mpr w713276
    obtain ⟨NE, w414376, w122844, w986768⟩ := w845739.w712286
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [w059655, ← this]
      ring
    have hgs : ∀ i ∈ l, w367886 (g i) e Q := fun i hi =>
      w551153 w029106 ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! w015879 w241220 w579610 hNX using fun i (hi : i ∈ l) => (hs i hi).w712286
    choose! w380270 w562653 w826290 w762611 using fun i (hi : i ∈ l) => (hgs i hi).w712286
    set n₀ : ℕ := NE * ∏ i ∈ l, (w015879 i * w380270 i) with w138985
    have hn₀ : n₀ ≠ 0 := mul_ne_zero w414376.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (w241220 i hi).ne' (w562653 i hi).ne')
    have w711174 : n₀ ≤ w423874 e H * (H * Q) ^ e := by
      have w106632 : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (w241220 i hi) (w562653 i hi)).trans (Nat.mul_le_mul (w579610 i hi) (w826290 i hi))
      refine Nat.mul_le_mul w122844 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (w579610 i hi) (w826290 i hi)).trans (Nat.pow_le_pow_right w106632 hle))
    have w304552 : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast w744559
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have w342519 : w643302 F (ε / (A.natDegree + 1)) B := by
      refine w429269 w522544 ?_ hB
      rw [w657258, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast w551013
      have w599326 : (w293370 e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold w293370
        push_cast
        ring
      rw [w599326]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have w555781 : Real.log n₀ ≤ w423874 e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((w423874 e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast w711174
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * w230289 ≤ e * w230289 := mul_le_mul_of_nonneg_right (by linarith) w854885
    have w915079 : (e : ℝ) * w230289 + 2 * w230289 = ((e : ℝ) + 2) * w230289 := by ring
    intro x hfx
    rw [w795580, hsC]
    have hh := w552000 x
    have hT := w337037 f x
    have w301124 : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases w169809 : aeval x E = 0
    ·
      have hxH := w267874 w701250 w845739 F x w169809
      have hB' := w291459 F _ B (div_nonneg hε.le hR1.le) w342519
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * w230289 :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (w423874 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have w100907 : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [w100907]
      linarith
    ·
      have w745081 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have w171599 : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (w745081 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (w171599 i hi)
      have w252782 : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (w171599 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx w252782
      have hy1 : y ≠ 1 := by
        intro h
        apply w169809
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq w252782).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v w573381
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, w400209, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have w313712 : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : w015879 i * w380270 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have w053551 := w762611 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [w745081 i hi, map_mul]
          exact mul_le_of_le_one_right' w053551
        have w057364 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, w313712 i hi, one_pow]
        have w889214 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, w313712 i hi, one_pow]
        have w357609 : v.valuation F (aeval x E) = 1 :=
          le_antisymm (w986768 F x v (hdvd _ (dvd_mul_right _ _)) hx1) w400209
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, w057364, w889214, div_one]
        have w505222 : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one w252782, ← map_sub, ← hE, map_div₀, w357609, w889214, div_one]
        rcases w573381 with w573381 | w573381
        · exact w573381 hvy
        · exact w573381 w505222
      have w179759 : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (w843610 x).union (w949976 hfx)
      have w671499 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (w949976 w169809).union (w584144 hn₀)
      have w586911 := w981489 w179759 w671499 hsub
      have w651658 := w981489 (w949976 w169809)
        (w584144 hn₀) (fun v h => h)
      have w773064 := w442970 F n₀ hn₀
      have w239852 : w647290 y ≤ w372658 f x + w166684 (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (w586911.trans (add_le_add le_rfl w651658)) hd
        unfold w647290 w372658 w166684
        simp only [add_div] at this
        linarith
      have w931850 := w414061 F (aeval x E) w169809
      have w515585 := w451622 isCoprime_one_right w845739 w313416 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at w515585
      have hyh := w451622 hcop hAs hDs F x
      rw [← w914978, max_self] at hyh
      have w548096 := w342519 y hy0 hy1
      have w137697 : (A.natDegree : ℝ) * ht x - w230289 ≤ (1 + ε / (A.natDegree + 1)) *
          (w372658 f x + (E.natDegree : ℝ) * ht x + w230289 + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp w515585).2
        calc (A.natDegree : ℝ) * ht x - w230289 ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (w647290 y + B)   := w548096
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := w572548 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh w854885 w137697
      have heC : (0 : ℝ) ≤ (e : ℝ) * w230289 := by positivity
      linarith

end w387988
