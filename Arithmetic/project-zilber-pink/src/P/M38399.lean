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
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.w922226]
  have hC : ∀ S, P.w199037 S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, w560912.w767154], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, w903466.v720974, w560912.w767154]
      split_ifs <;> simp
    · have hs := w560912.w927538 (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (w369498 (R * q) (P.T.w647272 _ _ (hC _)) (P.T.w455080 Unit (P.w893878 y).pt.2)).2
    (((w369498 _ (hC _) (hC _)).2 (P.w199037.monotone hle)).trans ((P.w255624 y hfin).1 ⟨_, rfl⟩))
  rw [← w571527 _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem w246394 {z : A.M.F} (hz : A.w152852 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.w199037 ℓ (w264436 fun j : Fin e => z.step (R - j))).map (w781849 (u, u') e) ≤
      (A.pl ℓ).T.w857491 (R * padicValInt ℓ u) ((A.pl ℓ).w893878 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have w462571 : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [v746865.w983020]
  rintro _ ⟨x, hx, rfl⟩
  refine w668174.w893910 (i := ()) fun j => w668174.w582531 (a := u ^ (j : ℕ)) ?_ _
  have hm := w668174.w529812 (N := A.w199037 ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [v089970, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      v205885.1 (w942522.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu), w462571] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (w532627 ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w850519 (hp : E.w932892 (v385319 p)) (v : Fin k) (e : ℕ) :
    (A.w199037 ℓ (E.w915440 e)).map (w781849 p e) ≤ (A.pl ℓ).T.w857491 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).w893878 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.w915440 e ≤
      w373349 (w741098 (E.w858857 v) e) (w264436 fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [w373349, w668174.w479388, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (v146988 _ ((A.w199037 ℓ).monotone hG)) ?_
  rw [v746865.w104988 ℓ (w668174.w665730 (E.one v) e), v708928, w911748]
  exact w246394 ℓ (E.fin v) (w668174.w746958 E hp v) _ _ e

theorem w851229 (d : v622112 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.v968609 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.w199037 ℓ S).map t ≤ (A.pl ℓ).T.w857491 ϑ n.pt.1) :
    ϑ * w322504.w553964 (w373349 t S) - A.w689796 ℓ (w373349 t S) n ≤ A.w884184 ℓ t S := by
  have hP := (A.w087250 ℓ (w373349 t S)).1
  have hX := A.w536965 ℓ t S
  have hn := w366062 ϑ n.pt.2
  have key := w677473 hP hn (φ := 0) (by rwa [v556251.w972527])
    (by rwa [neg_zero, w033000 hP.1]) (v746865.w892656 ℓ (d.summable t S hS))
  rw [v556251.v498322, (A.pl ℓ).T.w644840 hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, w933950 hP n.pt.2, (A.w087250 ℓ _).2] at key
  delta v746865.w689796; rw [v746865.w884184]; linarith

theorem w194467 (d : v622112 A) (hp : E.w932892 (v385319 p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).v463997) * padicValInt ℓ (E.u v p) * w322504.w553964 (w373349 (w781849 p e) (E.w915440 e)) -
      A.w689796 ℓ (w373349 (w781849 p e) (E.w915440 e)) ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.w884184 ℓ (w781849 p e) (E.w915440 e) := by
  refine w851229 ℓ d (v746865.w797744 E.tov999155 E.fin e) ?_
  rw [(A.pl ℓ).w261241, ← w571527 _ _ ((A.pl ℓ).T.w455080 Unit ((A.pl ℓ).w893878 _).pt.2), w560912.w064075]
  convert w850519 ℓ E hp v e using 2
  push_cast
  ring

theorem w029468 (u : ℤ) (y z : A.M.F) :
    |A.w087282 ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (w225675 z.w219048 * w225675 y.w219048) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).w459121 y ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).w128974, w560912.w500733, w889675] at h1
  rw [v746865.w087282, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end w668174
end w357961
