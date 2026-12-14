import P.M21329
import P.M48751
import P.M02668

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v875870
open w439130.w966260.w930355 (v721114 w526300)

private theorem w527509 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem w858737 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, v511997]
  | succ k ih => rw [pow_succ, v939105 z (pow_mem hx k) hx, ih, pow_succ]

private theorem w134446 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← v939105 z hx hx', mul_inv_cancel₀ h0, v511997]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem w616715 {F : Type} [Field F] [NumberField F] (hl : w110534)
    (w : w877358 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem w375048 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : w630835 N S ∣ w630835 N S' := by
  unfold w630835
  have h1 : v038148 (2 ^ S) ∣ v038148 (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem w366423 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.w131981 a X L k) (hL : L ≤ L') (hle : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (w920146 (by have := h.2.2.1; omega) le_rfl (w666759 hle) hs)⟩

private theorem w719243 (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem w318439 (hl : w110534) (w064394 : w311652) (hT : w819699)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.w131981 a 2 L 3) (hs : s < a) (w960052 : m ≤ a) (ht : ∀ j, 𝒢.w799124 2 L (t j))
    (hf : 𝒢.w799124 2 L f) (hσ : 𝒢.w799124 2 L σ)
    (w114966 : ∀ O : ValuationSubring 𝒢.K, w032380 O t → σ * f ^ m ∈ O) (w : w877358 F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (w630835 N (size (L + w353121 a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have w073567 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have w740289 : v721114 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := w719243 L
      omega
    · simp only [w526300, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.w799124 2 (L + w353121 a 1) (σ * f ^ m) := by
    have h := (w064394 F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa w073567 le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) w740289
    rwa [hden] at h
  have w107972 : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [v939105 𝒢.z hσ.1 (pow_mem hf.1 m), w858737 𝒢.z hf.1]
  rw [← w107972]
  by_cases w055743 : σ * f ^ m = 0
  · rw [w055743, v767216, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := w216371 a 1
  have w348897 : 2 * w353121 a 1 ≤ w353121 a 2 := w415844 a 1
  have w571228 : 2 * w353121 a 2 ≤ w353121 a 3 := w415844 a 2
  have w553280 : 2 * w353121 a 3 ≤ w353121 a 4 := w415844 a 3
  have w427754 : 2 * w353121 a 4 ≤ w353121 a 5 := w415844 a 4
  have hR1 : 𝒢.w131981 a 2 (L + w353121 a 1) 0 := w366423 𝒢 hP (by omega) (by rw [w231645]; omega)
  have w804725 : 𝒢.w799124 2 (L + w353121 a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((w064394 F 𝒢 a 2 (L + w353121 a 1)).2.2.2.2.1 _ hR1 hb).2
  have w043364 : 𝒢.w131981 a 2 (L + w353121 a 1 + 1) 0 :=
    w366423 𝒢 hP (by omega) (by rw [w231645]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + w353121 a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) w043364
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.w781718 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => w804725)
    (fun O hO => ⟨0, w527509 O (inv_ne_zero w055743)
      (by rw [inv_inv]; exact w114966 O hO)⟩) w N hw
  obtain ⟨hinv, w713276⟩ := w134446 𝒢.z hb.1 w804725.1 w055743
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => w713276 (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (w616715 hl w (w375048 N
    (w666759 (show L + w353121 a 1 + 1 + w353121 a 4 ≤ L + w353121 a 5 by omega))))

private theorem w126999 {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem w468602 {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w680862 (w064394 : w311652) (w531083 : v834387) (w259668 : w450958)
    {G : ℕ → ℕ} (hR : w805659.w210951 G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.w131981 a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.w799124 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + w353121 a 1 + w353121 a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with w350856
  have w073567 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := w216371 a 1
  have w348897 : 2 * w353121 a 1 ≤ w353121 a 2 := w415844 a 1
  have w571228 : 2 * w353121 a 2 ≤ w353121 a 3 := w415844 a 2
  have w221876 : 𝒢.w131981 a 2 L 0 := 𝒢.w594278 (by norm_num) hP
  have w114572 := (w064394 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) w221876 (hσ 0)
  have hr : ∀ l, 𝒢.w799124 2 (L + 1 + w353121 a 1) (r l) := fun l => by
    have h := w919850 𝒢 (w064394 F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.w781718 (by norm_num) le_rfl (by omega) (hσ l.succ)) w114572.2
    simpa [w350856, div_eq_mul_inv] using h
  have w870891 : 𝒢.w131981 a 2 (L + 1 + w353121 a 1) 2 := w366423 𝒢 hP (by omega) (by omega)
  have w283662 : 𝒢.w799124 2 (L + 1 + w353121 a 1) (𝒢.T i) :=
    𝒢.w781718 (by norm_num) le_rfl (by omega) (((w064394 F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have w197245 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((w531083 F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (w064394 F 𝒢 a 2 L).2.2.1 d
    have w573381 : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj w573381) i
  obtain ⟨P, hPs, hPe, w513159⟩ := (w531083 F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + w353121 a 1) (𝒢.T i) w870891 hind hr
    w283662 w197245
  set g₀ := size (L + 1 + w353121 a 1 + w353121 a 2) with hg₀
  have hbdd : v992012 g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w808703, -⟩ :=
    w259668 (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with w381514
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have w990265 : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have w432456 : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [w468602, ← w990265]
    have h := (w921950 𝒢.z _ hmem P).2
    rw [hPe, v767216] at h
    exact h.symm
  have w639332 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra w264725
    push Not at w264725
    apply w513159
    rw [w990265, ← w468602, w126999, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := w264725 (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (w808703 P hbdd) w639332 w432456
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [w351061.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [w381514, w350856, Function.comp_apply, div_eq_mul_inv]
      rw [v939105 𝒢.z (hσ l.succ).1 w114572.2.1, (w134446 𝒢.z (hσ 0).1 w114572.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem w140324 {a L n m k : ℕ} (w073567 : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + w353121 a 1 + w353121 a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + w353121 a 3) := by
  set M := L + 1 + w353121 a 1 + w353121 a 2 with w357003
  have w889174 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) w889174
    unfold size
    rw [pow_succ]
    omega
  have w206190 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have w354342 : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) w206190
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) w354342
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have w158765 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left w158765 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + w353121 a 3 := by
    have w348897 : 2 * w353121 a 1 ≤ w353121 a 2 := w415844 a 1
    have w571228 : 2 * w353121 a 2 ≤ w353121 a 3 := w415844 a 2
    have hc1 : 1000 ≤ w353121 a 1 := by
      simp only [w353121, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have w081660 : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + w353121 a 3) := w666759 hM

private theorem w375884 {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have w016899 : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg w016899 (sub_nonneg.2 hm)]
  have w034466 : 0 ≤ s * Q := mul_nonneg hs hQ
  have w387345 : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have w403273 : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) w034466]
  have w698199 : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) w034466]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg w034466 hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right w403273 hd, mul_le_mul_of_nonneg_right w698199 hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem w140572 : w474686 := by
  intro hl hF w259668 hR w064394 w531083 hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ w960052 ht hf hσ w732630 hind w114966 c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : w877358 F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (w630835 N (size (L + w353121 a 5))) := fun w l =>
    w318439 hl w064394 hT 𝒢 hP hs w960052 (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => w114966 (c w) O hO l) w N (hc w)
  have w221876 : 𝒢.w131981 a 2 L 0 := 𝒢.w594278 (by norm_num) hP
  have w084550 : 𝒢.z.val (σ 0) ≠ 0 := ((w064394 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) w221876 (hσ 0)).1 w732630
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((w064394 F 𝒢 a 2 L).2.2.2.2.1 (f i) w221876 (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := w439130.v875870.w474686.w709900 hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ w084550 hβ hb
  have w889387 : w805659.w210951 (w522146 0)^[9] := hR 0 (w522146 0) (w522146 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have w721131 := fun i => w680862 w064394 w531083 w259668 w889387 𝒢 hP ha hσ w732630 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + w353121 a 1 + w353121 a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := w140324 (n := 𝒢.s) hP.2.1 hP.1 w960052 hk
  have w160013 := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at w160013
  generalize (w522146 0)^[9] (size (L + 1 + w353121 a 1 + w353121 a 2)) = Q at w721131 w160013
  clear hk hnum w889387 hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => w721131 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact w375884 hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) w160013

end w439130.V.w121505
