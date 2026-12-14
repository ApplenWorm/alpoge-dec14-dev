import P.M26097
import P.M86607
import P.M71022
import P.M46422
import P.M67714
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset Polynomial w581521.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
end
theorem w948450 (m e n W c : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 m).v873474 ((w399838.Y.w943200 e).v873474 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 W).v873474 (w399838.Y.w943200 c))))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (K : ℕ) => ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 w277002 t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).v376620 t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, w277002, by linarith⟩ T)).add (Le.c z 2)).v376620
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
theorem w048308 (wr : w074782) (w109143 : w851932.w851079) (f1 : w230523.w459039) (w444202 : w810138.w527224.w248785) (w566004 : w399838.w814828.v541060) (ch : E.w253004) (D : w063846) : w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 3) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 3) w399838.Y.w943200 fun (c' : ℕ) =>
    ∀ 𝔱 x δ (N j : ℕ), w871026 D 𝔱 x → w036862 D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → w692049.w962158 (N ^ j) δ →
      ∃ π, w071842 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, w565168 D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := w110906 wr D
  obtain ⟨e, he⟩ := w566004
  obtain ⟨cH, ch⟩ := ch
  have w492572 : 0 < (2 * c).factorial * (w825663 D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  have := w399838.Y.w588642.w309973 (show Fintype.card (I c) ≤ 2 * c + 1 by rw [Fintype.card_coe, Int.card_Icc]; omega)
  refine ⟨c, (w948450 (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (w825663 D.L ℤ).det.natAbs) cH).v817128
    fun K hK 𝔱 x δ N j mt i f w314287 g w807418 => ?_⟩
  obtain ⟨π, R, ν, pj, w669257, w287700, t⟩ := proj w109143 mt i f w314287 g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r w575353 => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (w785698 σ.toRingHom).2 H
  have w105730 : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u w455039 hu using fun σ => H.w692204 (Hσ σ) (w105730 σ)
  obtain ⟨k, _, -, w456038, w475049⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, w455039 σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (w304938 D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 w475049)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (w456038.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have w005041 : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg w005041 fx
  haveI : NumberField L := {}
  have w588463 := Int.natAbs_pos.2 w669257
  have w113447 := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : w351293 D.L c h E) e => v392561 v H e w807418 t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (w825663 D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (w825663 D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 w588463) (Nat.cast_le.2 w287700)
    have w079641 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at w492572
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos w314287 w588463) w492572
  generalize N * R.natAbs * _ = r₁ at w113447 lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, w711549, b, w747348, w583709⟩ := w444202 _ q qp d
    obtain ⟨g1, -, g2⟩ := w113447 _ _ O.valuation h E H e0 (w117370 _ qp v nd)
    exact w583709 (fx σ (w304938 D.mem (H.w609940 _ (Hσ σ) (w105730 σ) g2 fun a => w711549 _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, w005041 a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b w747348)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos w575353 r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := v602423 (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have w597002 := H.v509008 (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) w005041
  have H' := (w785698 ι).2 ((w785698 (algebraMap L ℂ) (h := fun a => ⟨_, w005041 a⟩) (E := fun i => of fun a b => ⟨_, w597002 i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, w597002 0 a b⟩ : L)) = w770129 ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have w553964 : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (w113447 _ _ NormedField.valuation _ _ H' e1 (w117370 _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (w553964 _) (w553964 _) (w553964 _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => w553964 q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => w553964 q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
end w581521.w380013.A
