import P.M69338

open scoped BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem w104209 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem w449817 (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem w551574 {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem w976052 {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem w061195 (K : Type) [CommRing K] :
    (w385398 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [w385398]

private theorem w542476 (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (w658790 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n m) *
      WittVector.truncate n (1 + w385398 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (w385398 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (d + 1)) with hN
  have w595136 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, w976052 _ (w061195 _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (w658790 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [w658790, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := w551574 N d w595136
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (w449817 m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem w258320 {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : w443265 ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x w189267 ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (w940087 w U) * aeval x (v089293 (s := s) w (w940087 w U) U) := by
  classical
  have h1 : x w189267 * b 1 = 1 := by rw [mul_comm, ← pow_one (x w189267), hb]
  have hu : IsUnit (x w189267) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [v089293, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ w940087 w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x w189267 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (w940087 w U) * x w189267 ^ (w940087 w U - Finsupp.weight w a) *
      x w189267 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (w940087 w U) * x w189267 ^ (w940087 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem w963219 (K : Type) [Field K] (hn : 0 < n) :
    w295700 (ι := ι) (φ := φ) (s := s) K n hn (X (w727109 n hn)) = 1 := by
  rw [w295700, aeval_X, ite_eq_left rfl]

private theorem w343954 (K : Type) [Field K] (hn : 0 < n)
    {v : v973332 (fun _ : w443265 ι φ s => n)} (w573381 : v ≠ w727109 n hn) :
    w295700 K n hn (X v) = X v := by
  rw [w295700, aeval_X, ite_eq_right w573381]

private theorem w991506 (hn : 0 < n) (l : w443265 ι φ s) :
    WittVector.map (w295700 (w080701.w702044 p) n hn).toRingHom
      (w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) l) =
        w832543 p (w080701.w702044 p) n l := by
  have w713276 : ∀ {l : w443265 ι φ s} {m : ℕ} (h : m < n), l ≠ w189267 ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : v973332 (fun _ : w443265 ι φ s => n)) ≠ w727109 n hn := by
    rintro l m h hl he
    simp only [w727109, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ w189267 → WittVector.map (w295700 (w080701.w702044 p) n hn).toRingHom
      (w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) l) =
        w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [w317477, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact w343954 _ hn (w713276 hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (v129527 (w080701.w702044 p) (fun _ : w443265 ι φ s => n))).coeff m = 0 ∨
        (w385398 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (w061195 _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show w832543 p (w080701.w702044 p) n (Sum.inr (Sum.inl ())) =
      1 + w385398 p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [w317477, w385398, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact w963219 _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact w343954 _ hn (w713276 hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [w189267])

theorem w352183 (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom
        (w630725 p n ρ i)).coeff j =
      (w658790 p (w080701.w702044 p) n (w940087 (w445442 n k τ) (ρ i)) *
        aeval (w832543 p (w080701.w702044 p) n)
          (v089293 (s := s) (w445442 n k τ) (w940087 (w445442 n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom
        (w630725 p n ρ i)) =
      WittVector.truncate n
        (w658790 p (w080701.w702044 p) n (w940087 (w445442 n k τ) (ρ i)) *
          aeval (w832543 p (w080701.w702044 p) n)
            (v089293 (s := s) (w445442 n k τ) (w940087 (w445442 n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom
        (w317477 p (fun _ : ι => n) (w080701.w702044 p) l)) =
      WittVector.truncate n (w832543 (s := s) (φ := φ) p (w080701.w702044 p) n (Sum.inl l)) *
        WittVector.truncate n (w658790 p (w080701.w702044 p) n (w445442 n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [w317477, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w824519, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (w832543 (s := s) (φ := φ) p (w080701.w702044 p) n (Sum.inl l)) *
          WittVector.truncate n (w658790 p (w080701.w702044 p) n (w445442 n k τ l)))
          (ρ i) := by
        rw [w630725, w104209, w104209]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (w258320 (w445442 n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ w832543 p (w080701.w702044 p) n)
          (fun m => WittVector.truncate n (w658790 p (w080701.w702044 p) n m))
          (fun m => w542476 hn m)).trans ?_
        rw [map_mul, w104209]

theorem w609549 (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    w295700 (w080701.w702044 p) n hn ((w362266 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (w832543 p (w080701.w702044 p) n)
        (v089293 (s := s) (w445442 n k τ) (w940087 (w445442 n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [w362266, w290052]
  refine (WittVector.map_coeff (w295700 (w080701.w702044 p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (w295700 (w080701.w702044 p) n hn).toRingHom) ∘
      w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) = w832543 p (w080701.w702044 p) n :=
    funext (w991506 hn)
  rw [w104209, h]

end w403962.w089526
