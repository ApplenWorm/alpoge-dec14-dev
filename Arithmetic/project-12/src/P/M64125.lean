module
public import P.M03717
public import P.M97804

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w558655 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (w859182 e (H * H) * 2) ^ 4 + 1

theorem w555853 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w558655 e H ≤ w558655 e' H' := by
  have hb := w474134 he (Nat.mul_le_mul hH hH)
  unfold w558655
  gcongr

theorem w718374 : Primrec₂ w558655 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have w803135 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => w859182 p.1 (p.2 * p.2) :=
    w102044.comp Primrec.fst w803135
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (w462571.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) w803135
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (w859182 p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (w462571.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (w462571.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def w475112 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma w640920 (n : ℕ) (f : ℚ[X]) : (w475112 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma w892505 {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (w475112 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), w475112]
  simp [Algebra.smul_def]

private lemma w462886 (n : ℕ) (f : ℚ[X]) :
    w475112 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma w888295 (n : ℕ) (f : ℚ[X]) : (w475112 n f).support.card ≤ n + 1 := by
  classical
  have hsub : (w475112 n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [w462886]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma w113112 {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (w475112 n f).coeff s := by
  rw [w462886, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma w179873 {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (w733795 : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, w100591⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast w733795
  · push_cast
    rw [w100591, coeff_C_mul, hD]
    push_cast
    ring

private lemma w986814 {n k : ℕ} (hn : n ≤ k) : w196375 ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma w227959 {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [w892505 hp, w892505 hq]

private lemma w835611 {H h d K L N : ℝ} (hd : 0 < d) (w974735 : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma w019347 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![w475112 N p, w475112 N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (w640920 N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have w573381 := w227959 hp hq x
  rw [w573381] at h
  linarith

private lemma w526542 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have w573381 := w227959 hp hq x
  have hv' := congrFun w573381
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [w573381] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma w303330 {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma w351476 {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : w196375 P e H₀)
    (hQ : w196375 Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (w859182 e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with w902749
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, w859182 e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have w639332 : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![w475112 N P, w475112 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact w113112 (fun i => by simpa using hP.2 i) N s
    · exact w113112 (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![w475112 N P, w475112 N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (w888295 N _).trans (by simp; omega)
  have hK₁ := w313640 ![w475112 N P, w475112 N Q] one_pos w639332 hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, w836084, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with w595136 | w128625
    · refine ⟨0, by positivity, ?_⟩
      rw [w595136]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, w783369, hs₀⟩, ⟨m₁, hm₁, w110704, hs₁⟩⟩ :=
      w097680 hpq hP hQ w128625 (w986814 le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, w146137, hs₂⟩, ⟨m₃, w881370, w136179, hs₃⟩⟩ :=
      w097680 hpq hP hQ w128625 (f := X ^ 0) (w986814 (Nat.zero_le _))
    have w808111 : w859182 e H₀ * (1 + 1) = B := hB
    rw [w808111] at w783369 hs₀ w110704 hs₁ w146137 hs₂ w136179 hs₃
    have w733795 : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => w475112 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have w631092 : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact w113112 (w179873 hs₀.2 (w303330 w110704 w146137 w136179) w733795 (by ring)) _ s
      · exact w113112 (w179873 hs₁.2 (w303330 w783369 w146137 w136179) w733795 (by ring)) _ s
      · exact w113112 (w179873 hs₂.2 (w303330 w783369 w110704 w136179) w733795 (by ring)) _ s
      · exact w113112 (w179873 hs₃.2 (w303330 w783369 w110704 w146137) w733795 (by ring)) _ s
    have w638667 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (w888295 _ _).trans (by omega)
    have hK₂ := w313640 A (by positivity) w631092 w638667 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      w526542 hp hq (M := N - 1) (A := A) (fun a => w640920 _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [w892505 hc₀, w892505 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [w892505 hc₁, w892505 he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (w835611 hd (w019347 hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem w451622 {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : w367886 p e H)
    (hq : w367886 q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      w558655 e H := by
  obtain ⟨mp, hmp, w789827, w903077⟩ := hp
  obtain ⟨w246276, w125084, w084130, w774880⟩ := hq
  have hc0 : ((mp * w246276 : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have w146431 : (C ((w246276 : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have w144009 : w196375 (C ((mp * w246276 : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ w903077.1), fun i => ?_⟩
    obtain ⟨z, hz, w100591⟩ := w179873 (D := mp * w246276) w903077.2 w084130 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact w100591⟩
  have w692474 : w196375 (C ((mp * w246276 : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (w146431 ▸ w774880.1), fun i => ?_⟩
    obtain ⟨z, hz, w100591⟩ := w179873 (D := mp * w246276) w774880.2 w789827 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact w100591⟩
  have hu : IsUnit (C ((mp * w246276 : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * w246276 : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := w351476 ((isCoprime_mul_unit_left hu p q).mpr hpq) w144009 w692474 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end w387988
