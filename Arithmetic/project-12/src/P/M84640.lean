import P.M07758
import P.M40390
import P.M06116
import P.M35572
import P.M37779
import P.M12325
import P.M52863
import P.M02982
import P.M33586
import P.M46960
import P.M57434
import P.M53218
import P.M84602
import P.M38354
import P.M55367
import P.M60259
import P.M62908
import P.M04591
import P.M26683
import P.M29548
import P.M39045
import P.M82770
import P.M01668
import P.M00936
import P.M12869
import P.M18986
import P.M23275
import P.M59884

namespace w439130.v817492
open w439130.V.w618655 w387988 w439130.w559789 w439130.w559789.Field w832602.v556251 NumberField IsDedekindDomain Height Module

theorem w545194 {R : Type} [Field R] {u : Fin 4 → R} (h : w208215.w619517 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def w486558 : ℕ → ℕ := w126701^[2] fun b => (b + 2) ^ (b + 2)

theorem w234420 (b : ℕ) : w486558 b ≤ ack 12 b :=
  (w069405 w451509.w793718 2 b).trans ((w451509.w080053 6 5 b).trans (w451509.w336451 7 b 5))

theorem w858886 {G : ℕ → ℕ} (h : w767388 G) :
    w451509.w830581 (w126701^[2] G) ∧ w342707 fun m => w126701^[2] G m * (2 * m + 3) :=
  have w271445 : v383889 1 G (w126701^[1] G) := ⟨h, fun _ => le_rfl⟩
  have w630743 : v383889 1 (w126701^[1] G) (w126701^[2] G) := ⟨h.w812168 1, fun _ => le_rfl⟩
  ⟨w530595.w774331 _ _ w630743 (w897473.w493202 _ _ w271445.lift) (w530595.w030589 _ _ w271445.lift),
    w953249 (h.w812168 2).1 (w897473.w493202 _ _ w630743.lift)⟩

theorem w703992 : v534810 w945811 (w300917 w945811) w486558 (fun m => w486558 m * (2 * m + 3))
    (w949699 w365714 w602439 E.w160042) :=
  have j := w858886 (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  w739288 _ _ _ _ _ (w957207 w780095.2.2.1) (w786419 (w110834 w701237)) j.1 j.2 w422680
    w754596 w771658 w321270 w846737 (w480564 w316019 w213923 w171888) w107560
    w262877 w384804 w172067 w780122 w390814 w438935

theorem w124849 : w945811 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem w964264 : w534423 :=
  w002182 w234420 (fun d n => (E.w397164 d n).trans (w956406 9 _)) w124849
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) w703992

theorem w287530 : w335546 := w881496 _ (w786419 (w110834 w701237))

theorem w230105 (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : v774258 s) :
    (w208215.w619517 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * w611714 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  w964264 F s h

theorem w593747 : Field.w177257 := w058713 _ _ _ _ _ w703992 w287530

theorem w380759 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : v774258 fun i => c i * x i ^ N) :
    (w208215.w619517 fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (v655071 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (w230105 F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using w426321 (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem w687919 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (w376869 : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ v774258 fun i => c i * x i ^ N}.Finite :=
  w373118 (Nat.cast_nonneg _) w287530 hN w376869 (w230105 F)

theorem w966119 {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : v774258 s)
    (h : (w208215.w619517 fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * w611714 s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * w611714 s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using w451509.w203735 _ s p)

theorem v315885 {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem w601674 (s : Fin 4 → ℤ) (h : v774258 s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * w451509.v925712 s) ^ ack 13 29 :=
  v315885 (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (w705966 (fun s p => w966119 (B := ack 13) p (w230105 ℚ s p)) s h hg i)

theorem w816820 (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : v774258 fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  v315885 (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (v623652 (fun s p => w966119 (B := ack 13) p (w230105 ℚ s p)) c x k hk h hg i)

end w439130.v817492
