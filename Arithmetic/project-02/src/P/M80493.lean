import P.M34108
import P.M89165

open scoped BigOperators
open Classical
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w274618
variable {F : Type} [Field F] [NumberField F]

section w872074
variable {r : ℕ}

theorem w870955 (h2 : w699321) (hloc : w332718) {x : 𝓞 F} (hx : x ∈ w569765 F) : w780992 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have w573381 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ w573381), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ w573381), sub_zero]; exact Ideal.le_of_dvd he hx

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by
  simp [w168457, house_eq_sup']

theorem w120012 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := (w042895.w732037 F x y).1

theorem w783478 (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero => simp [w915336]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [w120012 (x ^ n) x]

theorem w586131 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : w168457 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, w168457 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [w915336]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [w120012 (g i) (∏ i ∈ s, g i)]

theorem v232594 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v121985 v (x * y) = v121985 v x + v121985 v y := by
  unfold v121985
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem v976526 (v : HeightOneSpectrum (𝓞 F)) : v121985 v (1 : 𝓞 F) = 0 := by
  unfold v121985; rw [Ideal.span_singleton_one]
  have w247376 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit w247376 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem v182947 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : v121985 v (x ^ n) = n * v121985 v x := by
  induction n with
  | zero => simp [v976526]
  | succ n ih => rw [pow_succ, v232594 v (pow_ne_zero _ hx) hx, ih]; ring

theorem w656026 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    v121985 v (∏ i ∈ s, g i) = ∑ i ∈ s, v121985 v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [v976526]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v232594 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem w308325 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ v121985 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem v107074 (f : v943885 r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [v943885.e]

def w069986 (f : v943885 r) : w667447 r → w667447 r := Sum.map id fun x => (f, x.2)

theorem w830591 (f : v943885 r) (i : Fin 5) : rename (w069986 f) (f.w185648 i) = f.w185648 i := by
  simp [v943885.w185648, w069986]

theorem w776135 (f : v943885 r) : rename (w069986 f) f.v206528 = f.v206528 := by
  unfold v943885.v206528; generalize f.v761929 = j; fin_cases j <;> simp [w069986]

theorem w796343 (f : v943885 r) : rename (w069986 f) f.snd = f.snd := by
  unfold v943885.snd; generalize f.v761929 = j; fin_cases j <;> simp [w069986]

theorem w233882 (f : v943885 r) : rename (w069986 f) f.v791575 = f.v791575 := by
  unfold v943885.v791575; split_ifs <;> simp [w830591]

theorem w041126 (f : v943885 r) : rename (w069986 f) f.top = f.top := by
  unfold v943885.top; split_ifs <;> simp [w830591, w776135, w796343]

theorem w589033 (f : v943885 r) : rename (w069986 f) f.v748800 = f.v748800 := by
  simp [v943885.v748800, w830591, w041126, w233882, w796343]

theorem w287687 (f : v943885 r) (s : Fin 6) : rename (w069986 f) (f.v489398 s) = f.v489398 s := by
  fin_cases s <;> simp [v943885.v489398, w830591, w041126, w776135, w796343]

theorem w029050 (f : v943885 r) : rename (w069986 f) f.lead = f.lead := by
  simp [v943885.lead, w830591, w041126, w233882]


theorem v910855 (r : ℕ) (hr : 1 ≤ r) : 0 < v440608 r := by unfold v440608; omega

theorem w000174 (r : ℕ) (hr : 1 ≤ r) : 50 * v440608 r * w807820 r ≤ w696125 r := by
  unfold w696125
  have h1 : 50 ≤ v440608 r * w807820 r := by
    unfold v440608 w807820; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * v440608 r * w807820 r = 50 * (v440608 r * w807820 r) := by ring
    _ ≤ (v440608 r * w807820 r + 1) ^ 2 := by nlinarith
    _ ≤ (v440608 r * w807820 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w959774 (r : ℕ) (hr : 1 ≤ r) : v440608 r * w807820 r + 1 ≤ w696125 r := by
  unfold w696125; exact Nat.le_self_pow (by norm_num) _

theorem v930255 (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ w696125 r := by
  have := w959774 r hr
  have w376869 : 8 ≤ w807820 r := by unfold w807820; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold v440608 at this; nlinarith

theorem w405602 (r : ℕ) (hr : 1 ≤ r) : 3 * v440608 r * w807820 r + 12 ≤ w696125 r := by
  unfold w696125
  have h1 : 50 ≤ v440608 r * w807820 r := by
    unfold v440608 w807820; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * v440608 r * w807820 r + 12 = 3 * (v440608 r * w807820 r) + 12 := by ring
    _ ≤ (v440608 r * w807820 r + 1) ^ 2 := by nlinarith
    _ ≤ (v440608 r * w807820 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w174030 (r : ℕ) (hr : 1 ≤ r) (f : v943885 r) : f.e < w696125 r := by
  have hD : r ^ 2 ≤ v440608 r * w807820 r := by
    unfold v440608 w807820; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := w959774 r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [v943885.e, Sum.elim_inl]; exact i.isLt
    · simp only [v943885.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end w872074

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => v121985 v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem v581318 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    v121985 v (![a, b, a + b] i) ≤ v121985 v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => v121985 v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem w671802 (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def w481695 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  v121985 v (![a, b, a + b] (top a b v)) - v121985 v (![b, a, a] (top a b v))

theorem w018495 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem w197157 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    v121985 v (![a, b, a + b] (top a b v)) = v121985 v (![b, a, a] (top a b v)) + w481695 a b v := by
  obtain ⟨i, hi⟩ := w018495 a b v (top a b v)
  have := v581318 a b v i
  rw [← hi] at this
  unfold w481695
  omega

def w473136 (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem w222257 (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ w473136 a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [w473136, Ideal.dvd_span_singleton]


theorem w467616 (r d ht θ w647290 w909225 w481345 w938219 SL w100351 w109107 w757144 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (w774704 : 40 * r ^ 2 ≤ ht) (hineq : w647290 + (1 + 2 / r) * w909225 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ w481345) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * w109107 + (r + 2) * w757144 + w481345) (w159613 : w109107 ≤ d * w647290) (hδ : w757144 ≤ d * w909225)
    (hX : d * (θ - ht - 4) ≤ w938219) (hM : d * (3 * ht - 8) ≤ w481345 + P) (hN : w100351 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * w481345 + (250000 * r - 1 / 2) * w938219 - (100000 * r + 3) * SL -
      6 * w100351 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have w975289 : r * w647290 + (r + 2) * w909225 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (w647290 + (1 + 2 / r) * w909225) = r * w647290 + (r + 2) * w909225 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + w481345 := by
    have h1 : r * w109107 ≤ r * (d * w647290) := mul_le_mul_of_nonneg_left w159613 hr0.le
    have h2 : (r + 2) * w757144 ≤ (r + 2) * (d * w909225) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * w647290 + (r + 2) * w909225) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left w975289 hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have w721156 : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * w481345 + (250000 * r - 1 / 2) * w938219 -
      (100000 * r + 3) * SL - 6 * w100351 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have w456038 : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (w481345 + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have w475049 : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * w938219 :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have w303567 : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + w481345) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have w824431 : 6 * r * (w100351 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have w353047 : 0 ≤ (3 * r - 3) * w481345 := mul_nonneg (by linarith) hSM
  have w629055 : 0 ≤ 6 * r * P := by positivity
  have w839076 : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have w670006 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have w085402 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have w136445 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at w456038 w475049 w303567 w824431 w353047 w629055 w839076 w670006 w085402 w136445 ⊢
  linarith

end w274618
end w439130.Flat.v033979
