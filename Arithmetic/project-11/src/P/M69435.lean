import P.M69338
import P.M51259
import Q.M31110

noncomputable section
namespace w403962.w089526
open w357961 w439130 w439130.E w357961.w560388.w846893 MvPolynomial

variable {ι φ : Type} {s : ℕ}

section w225906

variable {p : ℕ} [Fact p.Prime]

private theorem w521259 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : w300491 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : v129527 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem w866424 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {w103486 : ι' → ℕ}
    (z : w300491 p ι' K) (R : w300491 p ι (v129527 K w103486)) (P : v129527 K dep) :
    ev K w103486 z (ev K dep R P) = ev K dep (w300491.map (ev K w103486 z).toRingHom R) P := by
  change (ev K w103486 z).comp (aeval fun v : v973332 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, w300491.map, WittVector.map_coeff]
  rfl

end w225906

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def w876933 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : w300491 p (w443265 ι φ s) K) :
    w300491 p (w443265 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ w931646 n k τ v) * x v

private theorem w659576 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : w300491 p (w443265 ι φ s) K)
    (v : w443265 ι φ s) (j : ℕ) :
    (w876933 n k τ c x v).coeff j = c⁻¹ ^ (w931646 n k τ v * p ^ j) * (x v).coeff j := by
  rw [w876933, w548559.w704070, ← pow_mul]

private theorem w644281 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : w300491 p (w443265 ι φ s) K) (b : v174850 (fun _ : w443265 ι φ s => n)) (r : K) :
    ev K _ (w876933 n k τ c x) (monomial b r) =
      c⁻¹ ^ w223043 p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, w659576, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (w931646 n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ w223043 p n k τ b := by
    simp only [w223043, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem w772236 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : w300491 p (w443265 ι φ s) K) (F : v129527 K (fun _ : w443265 ι φ s => n))
    (hF : ∀ a ∈ F.support, w223043 p n k τ a ≤ N) :
    ev K _ (w876933 n k τ c x) (w746791 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (w746791 p K n k hn τ N F) := by
  rw [w746791, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : w223043 p n k τ (a + Finsupp.single (w727109 n hn) (N -
      w223043 p n k τ a)) = N := by
    rw [w223043, map_add, ← w223043, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [w644281, hw]

omit [Fact p.Prime] in
private theorem w693523 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : w300491 p (w443265 ι φ s) K) (hx : (x w189267).coeff 0 = 1)
    (F : v129527 K (fun _ : w443265 ι φ s => n)) :
    ev K _ x (w746791 p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [w746791, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x w189267).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section w665400

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem w849448 {n : ℕ} (x : w300491 p (w443265 ι φ s) K)
    (hx : (x w189267).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (w385398 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x w189267) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (w385398 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x w189267).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (w385398 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [w385398, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [w385398, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [w385398, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, w172910]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem w630131 {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : w300491 p (w443265 ι φ s) K) (hx : (x w189267).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l) *
          w658790 (ι := ι) (φ := φ) (s := s) p K n (w445442 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x w189267) ^ w445442 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := w849448 (n := n) x hx
  refine ⟨_, ?_, h1 ▸ w574501 hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, w317477, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [w658790, map_sum, map_mul, map_intCast, map_pow]

end w665400

private theorem w712769 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : v174850 (fun _ : w443265 ι φ s => n))
    (h : v957260 p (w629505 n k τ) a ≤ E) : w223043 p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (w223043 p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * v957260 p (w629505 n k τ) a := by
    simp only [w223043, v957260, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [w629505, w931646, w269440]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem w729798 {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : v129527 (w080701.w702044 p) (fun _ : ι => n)}
    (hP : w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P ∈
      w271546 p _ (w080701.w702044 p) (w629505 (s := s) n k τ) E)
    {z' : w443265 ι φ s → ℤ}
    (hz' : w093809 q ((p : ℤ) ^ n) (w797591 n k q J z u) (w706992 n k q J τ z u) z')
    (h0 : ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z')
      (w460771 (s := s) p (w080701.w702044 p) n k hn τ E (w824519 (s := s) p
        (w080701.w702044 p) n k τ P)) = 0) :
    ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P = 0 := by
  set K := w080701.w702044 p
  set I := w005506 n k q J
  have ht : (q : ℤ) ^ I * z' w189267 ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' w189267
  set c : K := (z' w189267 : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := w664217 p K z'
  set x' := w876933 n k τ c x
  have hx' : (x' w189267).coeff 0 = 1 := by
    have hx0 : (x w189267).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' w189267)
    rw [w659576, hx0]
    simp [w931646, w189267, hc]
  have hF0 : ev K _ x' (w824519 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← w693523 hn k τ (p ^ (n - 1) * E) x' hx',
      w772236 hn k τ _ c x (w824519 p K n k τ P) fun a ha =>
        w712769 hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [w824519, w866424, w521259 (w := w664217 p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := w630131 k τ x' hx' l
  have w245098 : z' (Sum.inl l) ≡ z l * z' w189267 ^ w445442 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * w445442 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ w445442 n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' w189267) ^ w445442 n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * w445442 n k τ l) * z' (Sum.inl l) *
          z' w189267 ^ w445442 n k τ l := by ring
      _ ≡ z l * z' w189267 ^ w445442 n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' w189267) ^ w445442 n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ w445442 n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' w189267 : WittVector p K)) ^ w445442 n k τ l
    rw [map_mul, map_mul, w053878 n w245098, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end w403962.w089526
