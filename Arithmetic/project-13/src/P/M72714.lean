import P.M63122
import P.M08332
import P.M07785

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w164430
open v747052 v747052.Sub v556251 w904492 w357961.w668174

variable (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w422231 : A.B.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (w257410.w465640 w257410.w762388 (A.B.w087250 ℓ ⊥).1 bot_le
    (by rw [(A.B.w087250 ℓ ⊥).2, w257410.w725224, w322504.w629957])).symm

theorem w115016 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.w199037 ℓ (S.map (w837720 A.F t)) = (A.B.w199037 ℓ S).map t := by
  refine le_antisymm ?_ (w860690.w536965 A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      w837720 A.F (a * b) = w837720 A.F a * w837720 A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : w837720 A.F s * w837720 A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - w837720 A.F t * w837720 A.F s = w837720 A.F (1 - t * s) := by
    rw [← mul,
      ← show w837720 A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [w677185 h', w677185 h, A.B.w373948, e, ← top_inf_eq (v747052.Sub.v663963 _ ⊥), A.B.w373948,
      w422231]
  exact inf_le_inf_right _ inf_le_right

theorem w532627 {z : A.M.F} (hz : A.w152852 z) (q : ℕ) (R j : ℝ) :
    (A.v132842 ℓ).T.w857491 (j * q) (A.B.w199037 ℓ (z.step (R - j))) ≤
      (A.v132842 ℓ).T.w857491 (R * q) ((A.v132842 ℓ).w893878 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [w560912.w767154]
    · rw [w560912.w927538 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.w199037 ℓ S ∈ (A.v132842 ℓ).T.C Unit := fun S => (A.B.w087250 ℓ S).1.1
  have lub := ((A.v132842 ℓ).w255624 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, w571527 _ _ (mem _),
    w369498 _ ((A.v132842 ℓ).T.w647272 _ _ (mem _)) ((A.v132842 ℓ).T.w455080 _ ((A.v132842 ℓ).w893878 _).pt.2)]
  refine le_trans ((w369498 _ (mem _) (mem _)).2 ((A.B.w199037 ℓ).mono step)) ?_
  rwa [A.B.w922226]

theorem w246394 {z : A.M.F} (hz : A.w152852 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.w199037 ℓ (w264436 fun j : Fin e => z.step (R - j))).map (w781849 (u, u') e) ≤
      (A.v132842 ℓ).T.w857491 (R * padicValInt ℓ u) ((A.v132842 ℓ).w893878 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine w893910 (i := ()) fun j => w582531 (a := u ^ (j : ℕ)) (w532627 A ℓ hz _ R j ?_) _
  rw [w860690.w983020] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.w199037 ℓ (z.step (R - j))).1 :=
    w004256.1 (w942522.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.w282760 ℓ _ (A.B.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact w529812 coord _

variable {A} {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ}

theorem w717161 (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    w615795 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((w615795 E v p : ℤ) : A.F) = E.v957874 v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [w615795, w904492.v999155.v957874, E.cast, w837720]
    rw [← cast, h, Int.cast_zero])

theorem w850519 (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.w199037 ℓ (E.w915440 e)).map (w781849 p e) ≤ (A.v132842 ℓ).T.w857491 (E.R v * padicValInt ℓ (w615795 E v p))
      ((A.v132842 ℓ).w893878 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.w915440 e ≤
      (w264436 fun j : Fin e => (E.z v).step (E.R v - j)).map (w837720 A.F (w741098 (E.w858857 v) e)) := by
    rw [show w837720 A.F (w741098 (E.w858857 v) e) = w741098 (w837720 A.F (E.w858857 v)) e from
      w902598 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (v146988 _ ((A.B.w199037 ℓ).mono le)).trans ?_
  rw [w115016 A ℓ (w665730 (E.one v) e), v708928, w911748]
  exact w246394 A ℓ (E.fin v) (w717161 E hp v) _ _ e

variable (A)

theorem w851229 {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.tow058570.v968609 S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.w199037 ℓ S).map t ≤ (A.v132842 ℓ).T.w857491 ϑ n.pt.1) :
    ϑ * w322504.w553964 (S.map (w837720 A.F t)) - A.B.w689796 ℓ (S.map (w837720 A.F t)) n ≤
        (A.B.w546686 ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.w087250 ℓ (S.map (w837720 A.F t))
  have low := w677473 (φ := 0) pure (w366062 ϑ n.pt.2) (h.trans_eq (v747052.Sub.w972527 _).symm)
    (by rw [neg_zero, w033000 pure.1]; exact w860690.w536965 A ℓ t S)
    (w860690.w892656 A ℓ (A.dg.summable t S hS))
  have shift := w933950 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, v498322, (A.v132842 ℓ).T.w644840 (w860690.w536965 A ℓ t S), ENNReal.toReal_zero] at low
  rw [w585747.w689796, w585747.w546686]
  linarith

end w164430

open v747052 v747052.Sub v556251 w164430 in
theorem w366808 : w164430 := by
  intro A k E ℓ p v e hp
  refine w851229 A ℓ (w860690.w797744 E e) ((w850519 ℓ E hp v e).trans_eq ?_)
  rw [w877358.w261241, ← w571527 _ _ ((A.v132842 ℓ).T.w455080 _ ((A.v132842 ℓ).w893878 _).pt.2), w560912.w064075,
      NNReal.coe_natCast]
  congr 1
  ring

end w439130.w906888.v602443.w237942
