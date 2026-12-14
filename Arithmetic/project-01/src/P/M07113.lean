import P.M34546

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section w225906

theorem w521259 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : w300491 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : v129527 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : v973332 (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem w866424 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {w103486 : ι' → ℕ} (z : w300491 p ι' K)
    (R : w300491 p ι (v129527 K w103486)) (P : v129527 K dep) :
    ev K w103486 z (ev K dep R P) = ev K dep (w300491.map (ev K w103486 z).toRingHom R) P := by
  change (ev K w103486 z).comp (aeval fun v : v973332 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, w300491.map, WittVector.map_coeff]
  rfl

end w225906

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def w185586 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : w300491 p (w056039 ι φ s) K) : w300491 p (w056039 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ w562748 n k τ v) * x v

theorem w192062 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : w300491 p (w056039 ι φ s) K) (v : w056039 ι φ s) (j : ℕ) :
    (w185586 n k τ c x v).coeff j = c⁻¹ ^ (w562748 n k τ v * p ^ j) * (x v).coeff j := by
  rw [w185586, w548559.w704070, ← pow_mul]

theorem w705479 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : w300491 p (w056039 ι φ s) K)
    (b : v174850 (fun _ : w056039 ι φ s => n)) (r : K) :
    ev K (fun _ : w056039 ι φ s => n) (w185586 n k τ c x) (monomial b r) =
      c⁻¹ ^ w544844 p n k τ b * ev K (fun _ : w056039 ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, w192062, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (w562748 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ w544844 p n k τ b := by
    simp only [w544844, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem w094800 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : v174850 (fun _ : w056039 ι φ s => n)) (m : ℕ) :
    w544844 p n k τ (a + Finsupp.single (v356603 n hn) m) = w544844 p n k τ a + m := by
  rw [w544844, w544844, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [v356603, w562748, w568198]

theorem w076644 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : w300491 p (w056039 ι φ s) K)
    (F : v129527 K (fun _ : w056039 ι φ s => n)) (hF : ∀ a ∈ F.support, w544844 p n k τ a ≤ N) :
    ev K (fun _ : w056039 ι φ s => n) (w185586 n k τ c x) (w904492 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : w056039 ι φ s => n) x (w904492 p K n k hn τ N F) := by
  simp only [w904492, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w705479, w094800, Nat.add_sub_cancel' (hF a ha)]

theorem w050046 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : w300491 p (w056039 ι φ s) K)
    (hx : (x w568198).coeff 0 = 1) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    ev K (fun _ : w056039 ι φ s => n) x (w904492 p K n k hn τ N F) = ev K (fun _ : w056039 ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [w904492, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : w056039 ι φ s => n) x (monomial (Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x w568198).coeff 0) ^ (N - w544844 p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem w220584 [CharP K p] {n : ℕ} (x : w300491 p (w056039 ι φ s) K) (hx : (x w568198).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x w568198) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x w568198).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom (w714695 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [w714695, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [w714695, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [w714695, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, w172910]

theorem w509455 [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : w300491 p (w056039 ι φ s) K)
    (hx : (x w568198).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 (ι := ι) (φ := φ) (s := s) p K n (w927159 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x w568198) ^ w927159 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := w220584 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((w927159 n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, w317477, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [w892533, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact w574501 hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem w919870 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : v174850 (fun _ : w056039 ι φ s => n))
    (h : v957260 p (w183838 n k τ) a ≤ E) : w544844 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : w056039 ι φ s, w183838 n k τ t = (w562748 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [w183838, w562748]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (w544844 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * v957260 p (w183838 (m + 1) k τ) a := by
    simp only [w544844, v957260, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, w269440]
    field_simp
    ring
  have h' : (w544844 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : w544844 p (m + 1) k τ a ≤ p ^ m * E)


theorem w430520 : w815561 := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep w579418
  have ht : (q : ℤ) ^ w529005 n k q J * z' w568198 ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep w568198
  have hl : ∀ l, (q : ℤ) ^ (w529005 n k q J * w927159 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : w080701.w702044 p := ((z' w568198 : ℤ) : w080701.w702044 p) with w839225
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' w568198 := (CharP.intCast_eq_zero_iff (w080701.w702044 p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ w529005 n k q J * z' w568198 :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ w529005 n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : w300491 p (w056039 ι φ s) (w080701.w702044 p) := w664217 p (w080701.w702044 p) z' with w099048
  have hx0 : (x w568198).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) (z' w568198)
    simp only [w099048, w664217, w839225]
    exact h
  set x' := w185586 n k τ c x with w634853
  have hx' : (x' w568198).coeff 0 = 1 := by
    rw [w634853, w192062, hx0]
    simp [w562748, w568198, hc]
  have hF : ∀ a ∈ (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P).support, w544844 p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => w919870 hn k τ E a (((Finsupp.mem_supported (w080701.w702044 p) _).mp hP) ha)
  have hF0 : ev (w080701.w702044 p) _ x' (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P) = 0 := by
    rw [← w050046 hn k τ (p ^ (n - 1) * E) x' hx', w634853, w076644 hn k τ _ c x _ hF]
    have h0 : ev (w080701.w702044 p) _ x (w904492 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * E)
        (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P)) = 0 := w579418
    rw [h0, mul_zero]
  rw [show ev (w080701.w702044 p) _ x' (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P) =
      ev (w080701.w702044 p) (fun _ : ι => n) (w300491.map (ev (w080701.w702044 p) _ x').toRingHom
        (fun l => w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) (Sum.inl l) *
          w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n (w927159 n k τ l))) P from w866424 x' _ P] at hF0
  rw [w521259 (w := w664217 p (w080701.w702044 p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := w509455 k τ x' hx' l
  have w245098 : z' (Sum.inl l) ≡ z l * z' w568198 ^ w927159 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' w568198 ^ w927159 n k τ l)
    have h2 := (ht.pow (w927159 n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (w529005 n k q J * w927159 n k τ l) * z' (Sum.inl l) * z' w568198 ^ w927159 n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ w529005 n k q J * z' w568198) ^ w927159 n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (w080701.w702044 p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (w080701.w702044 p)) *
        WittVector.truncate n ((z' w568198 : ℤ) : WittVector p (w080701.w702044 p)) ^ w927159 n k τ l := by
    rw [w053878 n w245098]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (w080701.w702044 p)) *
      WittVector.truncate n (x' w568198) ^ w927159 n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ w927159 n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (w080701.w702044 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ w927159 n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (w080701.w702044 p)) = _
      rw [map_pow]
    have e2 : x' w568198 = WittVector.teichmuller p c⁻¹ * ((z' w568198 : ℤ) : WittVector p (w080701.w702044 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' w568198 : ℤ) : WittVector p (w080701.w702044 p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end w439130.E.w735106
