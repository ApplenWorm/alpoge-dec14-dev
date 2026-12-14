import P.M68534
import P.M50212

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003
open Matrix
open Polynomial w209888.w543396 w581521.L
open w692049 (w277309 w962158)
theorem w842497 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (D : w063846) (hn : D.n ≤ w608293) {mm : ℕ} (_ : mm ≤ w608293) (w450325 : ∃ c ≤ w608293, w399838.w693945.w694372 ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ w399838.A 14 w608293, w399838.w693945.w700725 D mm c := by
  obtain ⟨c, _, w450325⟩ := w450325
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, w441559⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst w441559 he1; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun 𝔱 x B₀ a f d w057948 hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set w849624 := ad D.L ℤ a
  set w751243 := w849624.map ι
  have w087246 : ad D.L ℚ (w684624 a) = w277309 w849624 := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = w751243 := w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := w057948.1
  have H : w234091.w776185 D x (w684624 a) := by
    show ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ w729349 (w684624 a) = 0) ?_ ?_ ?_ ?_ w057948.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [w605519, w691207, w506176, show ad D.L ℚ (w684624 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [w729349]
    · rw [w611040, zero_mulVec]
    · intro y z _ _ hy hz; rw [w512220, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [w758509, smul_mulVec, hy, smul_zero]
  have w647299 := @ex D x hx (w684624 a) H w751243 hA
  have ex' : ∀ w064955 M2 : w427199 D.n ℂ, (∀ μ ∈ w467740 w751243, ∀ v, w751243 *ᵥ v = μ • v → w064955 *ᵥ v = M2 *ᵥ v) → w064955 = M2 :=
    fun w064955 M2 hh => w647299 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, w624511⟩ := v657442 w849624
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → w751243 *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := w376445 e (f.map ι)
    rw [← w179757, hT.w455305.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.w455305.2.2.2.2 μ (mem_rootSet.2 ⟨hT.w455305.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have w773264 : ∀ μ ∈ w467740 w751243, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ w467740 w751243 := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ w467740 w751243 → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have w582664 : ∀ {μ}, μ ∈ w467740 w751243 → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have w942729 : ((mm : ℂ) * ·) '' w467740 w751243 ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (w624511 μ m).1, ?_, fun σ => by simpa using sk k h ((w624511 μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (w773264 μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨w056814, w106705⟩ : ∃ w056814, w056814 = mm • w849624 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, w751243 *ᵥ v = μ • v → w056814.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [w106705, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := w450325 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨w513159, hPc, hqs, hm0, hz₀, w190203, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' w467740 w751243, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [w316891, Int.cast_natCast, ← u.zero (w582664 (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (w942729 hμ) (w582664 (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, w401770, w432643, w571516, w833284⟩ := w978979 w056814 _ (s1.image _) (fun w064955 M2 hh => ex' w064955 M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, w351613⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := w351613 ▸ w180846 hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => w351613 ▸ w180846 (hPc k).1 (hPc k).2 hz₀
  have w590547 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans w513159) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨w488775, w652742⟩ : ∃ w488775 : ℕ, w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have w274547 : 0 < C1 := by rw [w351613]; positivity
  have w322710 : 0 < w488775 := by rw [w652742]; positivity
  have w974173 : ρ.natAbs ≤ w488775 ^ D.n := by
    have t := w833284 w488775 (by exact_mod_cast w322710) fun μ hμ => (w246998 w590547 hyc (hRb μ (w942729 hμ)).2.1).trans_eq (by rw [w652742]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (w488775 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero w190203 hqz) w401770), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have w583709 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have w821773 : C1 ≤ (B + 2) ^ e1 := by
      rw [w351613, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) le_rfl) (Nat.pow_le_pow_left (w257202 _ _) _)
    have w259668 : w488775 ≤ (B + 2) ^ e2 := by
      calc w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := w652742
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact w583709) w821773)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [w441559, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans w821773)) (w974173.trans (Nat.pow_le_pow_left w259668 _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN w238911
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have w991969 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have w360162 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have w546357 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have w321784 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 w238911)
    have fN : (N : ZMod l) ≠ 0 := fun h => w321784 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have w250335 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ w360162
    have w193604 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => w250335 (by rw [h, map_zero])
    obtain ⟨w219224, w058584⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have w396826 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * w219224) := by linear_combination w058584
    have hu0 : (1 + N * w * w219224 : ℤ) ≠ 0 := fun h => w193604 (by rw [w396826, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [w020206]; exact Int.cast_ne_zero.2 w193604
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have w450000 : aeval (0 : ℂ) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(w809962 P q _ 0).1, u.zero (w582664 (.inl rfl)), ← (w809962 P q _ 0).2, inv_mul_cancel₀ n']
    have w222759 : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' w667311 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' w667311)
      rw [eval_mul, eval_mul, ← (w809962 P q _ 0).2] at this
      rw [(w809962 P q _ _).1, (w809962 P q _ _).1, (w809962 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := v939934 hx H hA w450000 fun μ m ν m' h => w222759 μ (w582664 m) ν (w582664 m') (w582664 h)
    have w794211 : ∀ μ ∈ w467740 w751243, ∀ k ≤ mm, aeval (k * μ) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, w450000, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [w222759 _ (sk k (by omega) m) μ (w582664 m) this, i (by omega), pow_succ]
    have w387345 : aeval (ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (w277309 w056814) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (w647299 fun μ m _ v k => by
        simp only [← map_pow, w179757]
        rw [w376445 (M := (ad D.L ℚ (w684624 a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), w376445 (M := (w277309 w056814).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, w794211 μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have w513829 : ∀ (A' : w427199 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, w751243 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ w467740 w751243, -μ ∈ w467740 w751243 → sg μ ∈ w467740 w751243) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg w791086 w376330 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (w647299 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : w427199 D.n ℤ)).map ι) fun μ m m' v k => (w511571 P 0 (w791086 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.w324956 _ (w582664 (w376330 μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have w979360 := w513829 w849624 id (fun μ v k => k) fun μ m _ => m
    have G2 := w513829 (-w849624) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, w119855⟩ := w277931 _ _ w979360 N w q _ w396826 hu0 w190203
    obtain ⟨H2, w775326⟩ := w277931 _ _ G2 N w q _ w396826 hu0 w190203
    have hs : s = ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H1) := by
      rw [← w119855, ← w020206, ← w672347, ← w087246]
    have hs' : aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H2) := by
      rw [← w775326, ← w020206, ← w672347, w087246, w277309, w277309, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (w849624.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (w684624 a)) _ = _
      rw [w087246]; exact w672347 P q _ w849624
    generalize hu : (1 + N * w * w219224 : ℤ) = u at hs hs' w396826 hu0
    obtain ⟨ε, w316566, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have w354415 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, w316566, Int.cast_mul]
    have w145165 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - w219224 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => w250335 ?_)
        rw [w396826, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) w219224)
          rwa [show u - ↑N * w * w219224 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, w354415]
      have hu' : (u : ℚ) = 1 + N * w * w219224 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro w139685 _
      set w752523 := aeval w056814 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set w182391 := aeval w056814 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set w299855 : w427199 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • w277309 (V * w752523)
      have w450716 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 w401770
      have w677812 : ∀ A X : w427199 D.n ℤ, w277309 A * w277309 X = w277309 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have w261986 : w277309 w056814 * w299855 = 0 := by
        have e : w299855 = (ρ : ℚ)⁻¹ • w277309 (ρ • 1 - V * w752523) := Matrix.ext fun i j => by
          simp only [w299855, w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, w677812, w571516]
        ext i j; simp [w277309]
      have hcol : ∀ j, ad D.L ℚ (w684624 a) *ᵥ (fun k => w299855 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun w261986 i) j
        rw [w106705, show w277309 (mm • w849624) = (mm : ℚ) • w277309 w849624 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm w849624).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [w087246]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (w277309 w849624 * w299855) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * w299855 = w299855 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * w299855 = w299855 := Nat.rec (motive := fun k => s ^ k * w299855 = w299855) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 ∈ w076561 l 𝔱 := by
        have e : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 = ∑ j, w139685 j • w209888.w827376 (fun k => w299855 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.v734540, w209888.w827376, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have w272961 : w277309 w182391 = (aeval (w056814.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have w791086 := w179757 (evalRingHom (q.eval 0 * N * w)) (w056814.map C) P
        rw [show (w056814.map C).map (evalRingHom (q.eval 0 * N * w)) = w056814 from Matrix.ext fun i j => by simp] at w791086
        ext i j
        simp only [w182391, map_sub, aeval_C, ← w791086, Algebra.algebraMap_eq_smul_one, w277309, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, w020206, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have w641307 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = w277309 w182391 := by
        rw [w272961, w387345, w672347, w020206, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 w193604), one_smul]
      have hS := w355488 (l := l) w641307
      rw [w624871] at hS
      have w158248 : ((ρ : ℤ) : ℚ) • (1 - w299855) = w277309 (V * w752523) := by
        simp only [w299855, sub_sub_cancel, smul_smul, mul_inv_cancel₀ w450716, one_smul]
      have hP := w355488 (l := l) w158248
      rw [w624871] at hP
      have hK : V * w182391 * (V * w752523) = (ρ • 1 + V * (w182391 - w752523)) * (V * w752523) := by
        calc V * w182391 * (V * w752523) = V * w752523 * (V * w752523) + V * (w182391 - w752523) * (V * w752523) := by noncomm_ring
          _ = _ := by rw [w432643, add_mul, smul_mul, one_mul]
      have w435328 : w182391.map φ = w752523.map φ := by
        simp only [w182391, w752523]
        rw [w179757, w179757, w790081, w790081, hφt]
      have w691230 : φ.mapMatrix (ρ • 1 + V * (w182391 - w752523)) = φ ρ • (1 : w427199 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ w182391, RingHom.mapMatrix_apply φ w752523, w435328, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have w557112 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (w182391 - w752523)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, w691230, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ w546357 e
      have hSP : (E.v734540 (s ^ mm) : w427199 D.n ℚ_[l]) * E.v734540 w299855 = E.v734540 w299855 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.v734540 w299855 *ᵥ w139685, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact w536662 _ _ _ V w182391 (V * w752523) _ ρ w193604 w401770 hS hP hK w557112 hSP w139685
end w581521.w248003
