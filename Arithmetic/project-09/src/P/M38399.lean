module

public import P.M07785
import P.M07387

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w668174
open v746865 w904492 v747052.Sub v556251
variable {A : v746865} (ℓ : Nat.Primes)

theorem w532627 {z : A.M.F} (hz : A.w152852 z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.w857491 (j * q) (A.w199037 ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.w857491 (R * q) ((A.pl ℓ).w893878 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [w560912.w767154]
    · rw [w560912.w927538 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.w199037 ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.w087250 ℓ S).1.1
  have lub := ((A.pl ℓ).w255624 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, w571527 _ _ (mem _),
    w369498 _ ((A.pl ℓ).T.w647272 _ _ (mem _)) ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 _).pt.2)]
  refine le_trans ((w369498 _ (mem _) (mem _)).2 ((A.w199037 ℓ).mono step)) ?_
  rwa [A.w922226]

theorem w246394 {z : A.M.F} (hz : A.w152852 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.w199037 ℓ (w264436 fun j : Fin e => z.step (R - j))).map (w781849 (u, u') e) ≤
      (A.pl ℓ).T.w857491 (R * padicValInt ℓ u) ((A.pl ℓ).w893878 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine w893910 (i := ()) fun j => w582531 (a := u ^ (j : ℕ)) (w532627 ℓ hz _ R j ?_) _
  rw [w983020] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.w199037 ℓ (z.step (R - j))).1 :=
    w004256.1 (w942522.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact w529812 coord _

variable {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w850519 (hp : E.w932892 (v385319 p)) (v : Fin k) (e : ℕ) :
    (A.w199037 ℓ (E.w915440 e)).map (w781849 p e) ≤ (A.pl ℓ).T.w857491 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).w893878 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.w915440 e ≤ w373349 (w741098 (E.w858857 v) e) (w264436 fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [w373349, w479388, ← E.cast]
    exact iInf_le _ v
  refine (v146988 _ ((A.w199037 ℓ).mono le)).trans ?_
  rw [w104988 ℓ (w665730 (E.one v) e), v708928, w911748]
  exact w246394 ℓ (E.fin v) (w746958 E hp v) _ _ e

theorem w851229 (d : v622112 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.v968609 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.w199037 ℓ S).map t ≤ (A.pl ℓ).T.w857491 ϑ n.pt.1) :
    ϑ * w322504.w553964 (w373349 t S) - A.w689796 ℓ (w373349 t S) n ≤ A.w884184 ℓ t S := by
  obtain ⟨pure, rk⟩ := A.w087250 ℓ (w373349 t S)
  have low := w677473 (φ := 0) pure (w366062 ϑ n.pt.2) (h.trans_eq (v747052.Sub.w972527 _).symm)
    (by rw [neg_zero, w033000 pure.1]; exact A.w536965 ℓ t S) (w892656 ℓ (d.summable t S hS))
  have shift := w933950 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, v498322, (A.pl ℓ).T.w644840 (A.w536965 ℓ t S), ENNReal.toReal_zero] at low
  rw [w689796, w884184]
  linarith

theorem w194467 (d : v622112 A) (hp : E.w932892 (v385319 p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).v463997) * padicValInt ℓ (E.u v p) * w322504.w553964 (w373349 (w781849 p e) (E.w915440 e)) -
      A.w689796 ℓ (w373349 (w781849 p e) (E.w915440 e)) ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.w884184 ℓ (w781849 p e) (E.w915440 e) := by
  refine w851229 ℓ d (w797744 _ E.fin e) ((w850519 ℓ E hp v e).trans_eq ?_)
  rw [w877358.w261241, ← w571527 _ _ ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 _).pt.2), w560912.w064075, NNReal.coe_natCast]
  congr 1
  ring

theorem w029468 (u : ℤ) (y z : A.M.F) :
    |A.w087282 ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (w225675 z.w219048 * w225675 y.w219048) := by
  have h := (A.pl ℓ).w459121 y ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast] at h
  rw [w087282, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end w668174
end w357961
