import P.M86133
import P.M32220

noncomputable section

namespace w439130.w893729.v234420.w575130

open w902588 Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [w030724 k K]

theorem w961319 (hL : w325526) (Q : w877358 k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.v494659 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.v121985 f = 0 := by
  have w029106 : Q.v494659 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.w252861 k K Q 0 _ _ (Q.w826404 (by norm_num) h) (Q.w133803 hL.w041664 a)
  have w713276 : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.w621548 hL.w633397 h
    rw [neg_neg] at h3
    exact ha (Q.w493646 hL.w041664 h3)
  refine ⟨w713276, ?_⟩
  have h0 : 0 ≤ Q.v121985 f := (Q.w428718 w713276).mp w029106
  by_contra h1
  have w860464 : Q.v494659 1 f := (Q.w428718 w713276).mpr (by omega)
  have h3 := Q.w305260 hL.w633397 hL.w252861 w860464 h
  rw [sub_sub_cancel] at h3
  exact ha (Q.w493646 hL.w041664 h3)

theorem w849166 (hL : w325526) (Q : w877358 k K) {x : K} (hx : Q.v494659 0 x) (p : k[X]) :
    Q.v494659 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.w133803 hL.w041664 a
  | add p q hp hq => rw [map_add]; exact hL.w252861 k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.w058150 hL.w633397 ih hx

theorem w932929 (hL : w325526) (Q : w877358 k K) {x : K} {c : k} (hx : Q.v494659 0 x)
    (ht : Q.v494659 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.v494659 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.w058150 hL.w633397 ht (w849166 hL Q hx s)

end Ord

def w455119 (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section w799124

variable {x : K} {c : k}

theorem w900259 (p : k[X]) : w455119 x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem w246867 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : w455119 x c r) (hs : w455119 x c s) : w455119 x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem w924915 {r s : K} (hr : w455119 x c r) (hs : w455119 x c s) : w455119 x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem w207758 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, w455119 x c (f i)) :
    w455119 x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w900259 (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact w246867 hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w228132 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : w455119 x c r) :
    w455119 x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem v075329 (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem w962091 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (w846707 : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, w455119 x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using w900259 (x := x) (c := c) 0⟩
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := v075329 x c w190203
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end w799124

section w963174

variable [w030724 k K] {x : K} {c : k}

theorem w113322 (hL : w325526) (Q : w877358 k K) (hx : Q.v494659 0 x)
    (ht : Q.v494659 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.v121985 (aeval x q) = 0 :=
  w961319 hL Q hq (w932929 hL Q hx ht q)

theorem w819490 (hL : w325526) (Q : w877358 k K) (hx : Q.v494659 0 x)
    (ht : Q.v494659 1 (x - algebraMap k K c)) {r : K} (hr : w455119 x c r) : Q.v494659 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, w472461⟩ := w113322 hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.v494659 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.w926864 hL.w633397 h0, w472461]; simp)
  simpa using Q.w058150 hL.w633397 (w849166 hL Q hx p) hi

theorem w316546 (hL : w325526) (Q : w877358 k K) (hx : Q.v494659 0 x)
    (ht : Q.v494659 1 (x - algebraMap k K c)) (w846707 : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.v494659 0 r) : w455119 x c r := by
  have he : 1 ≤ Q.v121985 (x - algebraMap k K c) := (Q.w428718 w846707).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using w900259 (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using w900259 (x := x) (c := c) 0
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, w221290⟩ := v075329 x c w190203
  obtain ⟨m', p₁, hp₁, hpe⟩ := v075329 x c hp0
  obtain ⟨w775272, w009731⟩ := w113322 hL Q hx ht hq₁
  obtain ⟨w505306, hp₁o⟩ := w113322 hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [w221290, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have w462571 : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [w462571]
    field_simp
  · exfalso
    have w713276 : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.w428718 w713276).mp hr0
    rw [Q.w620740 hL.w633397 hp hq, hpe, w221290, hL.w633397 k K Q _ _ (pow_ne_zero _ w846707) w505306,
      hL.w633397 k K Q _ _ (pow_ne_zero _ w846707) w775272, Q.v182947 hL.w633397 w846707,
      Q.v182947 hL.w633397 w846707, hp₁o, w009731] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end w963174

theorem w865025 [w030724 k K] (hL : w325526) (X : Frame k K) (Q : w877358 k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.v121985 h = m + 1) : X.D h ≠ 0 ∧ Q.v121985 (X.D h) = m - X.K Q := by
  have : CharZero k := w030724.w734117 (F := K)
  set z := Q.v901826 with w080598
  have hz : Q.v121985 z = 1 := Q.w768506 hL.w477299
  have w333658 : z ≠ 0 := Q.w211839 hL.w477299
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.v511322] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.w041664 k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨w094225, hDz⟩ := hL.w348956 k K z hnc
  have w886360 := hL.w302471 k K w094225 X.D z hDz
  obtain ⟨w566436, w845572⟩ := X.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 Q hz
  have w028350 : ∀ f ∈ Q.R, w094225 f ∈ Q.R := by
    have hE := hL.w078483 k K Q z (w094225.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (w094225.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with w381514
  have w042980 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ w333658
  have hw0 : w ≠ 0 := div_ne_zero hh w042980
  have hwo : Q.v121985 w = 0 := by
    rw [w381514, Q.w620740 hL.w633397 hh w042980, Q.v182947 hL.w633397 w333658, hm, hz]; push_cast; ring
  have w447218 : w ∈ Q.R := (hL.w130204 k K Q w).mpr (Or.inr hwo.ge)
  have w188873 : Q.v494659 0 (w094225 w) := (hL.w130204 k K Q _).mp (w028350 w w447218)
  have w376021 : h = z ^ (m + 1) * w := by rw [w381514]; field_simp
  set v := Q.val w with w826706
  have hv1 : Q.v494659 1 (w - algebraMap k K v) := Q.w086193 hL.w701526 (Or.inr hwo.ge)
  have w961853 : v ≠ 0 := by
    intro w573381
    rw [w573381, map_zero, sub_zero] at hv1
    have h2 := (Q.w428718 hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * w094225 w with w657862
  have w709211 : w094225 h = z ^ m * u := by
    rw [w376021, Derivation.leibniz, Derivation.leibniz_pow, hDz, w657862]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.v494659 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * w094225 w := by
      rw [w657862, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.w252861 k K Q 1 _ _ ?_ ?_
    · simpa using Q.w058150 hL.w633397 (Q.w133803 hL.w041664 ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.w058150 hL.w633397 (Or.inr hz.ge : Q.v494659 1 z) w188873
  obtain ⟨hu0, huo⟩ := w961319 hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) w961853) hu
  have w393951 : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) w886360
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, w709211]
  have w172296 : z ^ m ≠ 0 := pow_ne_zero _ w333658
  refine ⟨?_, ?_⟩
  · rw [w393951]; exact mul_ne_zero w566436 (mul_ne_zero w172296 hu0)
  · rw [w393951, hL.w633397 k K Q _ _ w566436 (mul_ne_zero w172296 hu0), hL.w633397 k K Q _ _ w172296 hu0,
      Q.v182947 hL.w633397 w333658, hz, huo, w845572]
    ring

end w439130.w893729.v234420.w575130

namespace w439130.w893729.v234420

open w902588 Polynomial IntermediateField w575130

theorem w025370 : w441424 := by
  intro hL w252782 k K _ _ _ _ X Q n e a hx w477261 hreg
  obtain ⟨hnc, -, hK⟩ := w252782 k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with w709570
  have w038255 : Q.v494659 1 t := Q.w086193 hL.w701526 hx
  have w846707 : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.v121985 t := (Q.w428718 w846707).mp w038255
  have w552198 : X.K Q = Q.v121985 t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.v121985 t = E := ⟨(Q.v121985 t).toNat, by omega⟩
  suffices w400209 : E = 1 by rw [w552198, hE, w400209]; norm_num
  by_contra w400209
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (w113322 hL Q hx w038255 hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, w455119 X.x c (r j)) ∧ h = ∑ j, r j * e j
  have w126389 : ∀ h, M h → Q.v494659 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.w479887 hL.w252861 _ 0 _ fun j _ => ?_
    simpa using Q.w058150 hL.w633397 (w819490 hL Q hx w038255 (hr j)) (hreg j).1
  have ha : ∀ j l, w455119 X.x c (a j l : K) := fun j l =>
    w316546 hL Q hx w038255 w846707 (a j l).2 ((hreg j).2.2 l)
  have w682920 : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => w246867 hU
      (w228132 hU X.D X.hD (hr l)) (w207758 hU _ _ fun j _ => w924915 (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.w768506 hL.w477299
  have w333658 := Q.w211839 hL.w477299
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (w477261 ▸ Submodule.mem_top (x := Q.v901826))
  choose m hm using fun j => w962091 hU w846707 (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have w646646 : M (t ^ N * Q.v901826) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show w455119 X.x c (t ^ N * (b j : K))
      rw [h1]
      refine w924915 ?_ (hm j)
      have h2 := w900259 (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.v121985 h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, w767005⟩ := w865025 hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.w428718 hD0).mp (w126389 _ (w682920 h hM))
      rw [w767005, w552198, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, w767005⟩ := w865025 hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (w682920 h hM) hD0 (by rw [w767005, w552198, hE]; push_cast; ring)
  have w767044 : t ^ N * Q.v901826 ≠ 0 := mul_ne_zero (pow_ne_zero _ w846707) w333658
  exact hdesc N _ w646646 w767044 (by
    rw [hL.w633397 k K Q _ _ (pow_ne_zero _ w846707) w333658, Q.v182947 hL.w633397 w846707, hE, hz]; ring)

end w439130.w893729.v234420
