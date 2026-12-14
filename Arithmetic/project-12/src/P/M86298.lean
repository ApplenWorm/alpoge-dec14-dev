import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w104209 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem w426213 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem w551574 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem w976052 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem w361148 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) := rfl

theorem w414992 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n w568198 = 1 + w714695 p K n := rfl

theorem w920679 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem w369330 {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : w056039 ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt w568198 ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (w110935 w U) * aeval pt (hom (s := s) w (w110935 w U) U) := by
  classical
  have h1 : pt w568198 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt w568198), hb]
  have hu : IsUnit (pt w568198) := ⟨⟨pt w568198, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ w110935 w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt w568198 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt w568198 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (w110935 w U) * pt w568198 ^ (w110935 w U - Finsupp.weight w a) * pt w568198 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (w110935 w U) * pt w568198 ^ (w110935 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem w204577 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    w754557 (ι := ι) (φ := φ) (s := s) K n hn (X (v356603 n hn)) = 1 := by
  rw [w754557]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem w981877 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : v973332 (fun _ : w056039 ι φ s => n))
    (w573381 : v ≠ v356603 n hn) : w754557 K n hn (X v) = X v := by
  rw [w754557]
  refine (aeval_X _ _).trans ?_
  exact if_neg w573381

theorem w116300 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (w714695 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [w714695]

theorem w976344 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (w219224 : ℕ) :
    WittVector.truncate n (w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n w219224) *
      WittVector.truncate n (1 + w714695 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n) ^ w219224 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (w714695 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (m + 1)) with w902749
  have hN : N ^ (m + 1) = 0 := by
    rw [w902749, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, w976052 _ (w116300 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ w219224, WittVector.truncate (m + 1) (w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (m + 1) w219224) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro w219224
    simp only [w892533, map_sum, map_mul, map_intCast, map_pow, w902749]
  rw [map_add, map_one, ← w902749]
  induction w219224 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ w219224 ih =>
    rw [hB] at ih ⊢
    have step := w551574 N m hN (fun i => (-1 : ℤ) ^ i * ((w219224 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ)) (by simp) (fun i => w426213 w219224 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ w219224), ← mul_assoc, step, ih]

end

theorem w354010 : w299121 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have w592256 : ∀ x y : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply w592256
    have w990265 : ∀ l : ι, WittVector.truncate n (WittVector.map (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom
        (w317477 p (fun _ : ι => n) (w080701.w702044 p) l)) =
        WittVector.truncate n (w768393 (s := s) (φ := φ) p (w080701.w702044 p) n (Sum.inl l)) *
          WittVector.truncate n (w892533 (s := s) (φ := φ) p (w080701.w702044 p) n (w927159 n k τ l)) := by
      intro l
      rw [← map_mul, w361148]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [w317477, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w049056, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom
          (w465968 p n ρ i))
        = aeval (fun l => WittVector.truncate n (w768393 (s := s) (φ := φ) p (w080701.w702044 p) n (Sum.inl l)) *
            WittVector.truncate n (w892533 (s := s) (φ := φ) p (w080701.w702044 p) n (w927159 n k τ l))) (ρ i) := by
          rw [show w465968 p n ρ i = aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i) from rfl,
            w104209, w104209]
          simp only [Function.comp_def, w990265]
      _ = WittVector.truncate n (w892533 (s := s) (φ := φ) p (w080701.w702044 p) n (w110935 (w927159 n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ w768393 (s := s) (φ := φ) p (w080701.w702044 p) n)
              (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)) :=
          w369330 (w927159 n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ w768393 p (w080701.w702044 p) n)
            (fun w219224 => WittVector.truncate n (w892533 p (w080701.w702044 p) n w219224))
            (fun w219224 => by
              simp only [Function.comp_apply, w414992]
              exact w976344 p n hn w219224)
      _ = _ := by rw [map_mul, w104209]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w056039 ι φ s => n))).coeff m = 0 ∨
        (w714695 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (w116300 p _ n)
      · exact Or.inl (h1 m h)
    have w428092 : ∀ l : w056039 ι φ s, WittVector.map (w754557 (w080701.w702044 p) n hn).toRingHom
        (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) l) = w768393 p (w080701.w702044 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [w361148]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [w317477, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact w981877 _ n hn _ (fun h => by
            have := congrArg (fun v : v973332 (fun _ : w056039 ι φ s => n) => v.1.1) h
            simp [w568198, v356603] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + w714695 p (w080701.w702044 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [w317477, w714695, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact w204577 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact w981877 _ n hn _ (fun h => by
              have := congrArg (fun v : v973332 (fun _ : w056039 ι φ s => n) => v.1.2) h
              simp [v356603] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [w920679]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [w317477, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact w981877 _ n hn _ (fun h => by
            have := congrArg (fun v : v973332 (fun _ : w056039 ι φ s => n) => v.1.1) h
            simp [w568198, v356603] at this)
        · rw [dif_neg hm, map_zero]
    have hr : w307856 (s := s) p n k τ ρ u (Sum.inl i) = aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p))
        (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)) := rfl
    have hc : w754557 (w080701.w702044 p) n hn ((aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p))
        (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (w754557 (w080701.w702044 p) n hn).toRingHom (aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p))
          (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, w104209]
    simp only [Function.comp_def, w428092]

end w439130.E.w735106
