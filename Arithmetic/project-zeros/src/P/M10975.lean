module

public import P.M58295
public import P.M47483
public import P.M52114

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w270536

open w357961 w357961.w080701 w883580.Field w920300.w196431.v556251

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w797574 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → w032032 z a →
      B.T.v992012 ((B.w340776 Λ h).v485645.v885041 z).pt.1 φ := by
  set v := (B.w340776 Λ h).v485645 with w573381
  refine ⟨2 * a + w236842 h, fun z hfin hz => ?_⟩
  have w189081 : Λ ∈ B.T.C Unit := B.T.w455080 _ h.1
  have w011053 : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := w357961.v556251.w909028
    simpa [w357961.v556251.w972527] using h0
  have w215440 := v.w255624 z hfin
  have w630002 : ∀ S, v.w199037 S ∈ B.T.C Unit := fun S => (v.pure S).1
  have w683831 : ∀ S, v.w199037 S ≤ v.T.o := fun S => by
    simpa [w357961.v556251.w972527] using (v.pure S).2.1
  have w430777 : (v.w893878 z).pt.1 ∈ B.T.L Unit := (v.w893878 z).pt.2
  have hXC : (v.w893878 z).pt.1 ∈ B.T.C Unit := B.T.w455080 _ w430777
  have w800715 : B.T.w857491 a Λ ≤ (v.w893878 z).pt.1 := by
    apply w215440.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.w557385, neg_neg]
    rfl
  have w974735 : (v.w893878 z).pt.1 ≤ B.T.w857491 (-a) Λ := by
    apply w215440.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.w422231]
      change B.T.w857491 (-β) ⊥ ≤ B.T.w857491 (-a) Λ
      rw [w357961.v556251.w831405]
      exact bot_le
    · push_neg at hβ
      change B.T.w857491 (-β) (v.w199037 (z.step β)) ≤ B.T.w857491 (-a) Λ
      exact ((w357961.v556251.w369498 (-β) (w630002 _) w189081).2 (w683831 _)).trans
        (w357961.v556251.w884251 (by linarith) w189081)
  have hY : (v.v885041 z).pt.1 = B.T.w857491 z.v463997 (v.w893878 z).pt.1 := v.w261241 z
  have hm := abs_le.1 (w357961.w080701.w032032.w847700 hz v.w136977).2
  have hΛ := w113387 h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.w857491 (2 * a + w236842 h) B.T.o ≤ B.T.w857491 (z.v463997 + a + w236842 h) B.T.o :=
          w357961.v556251.w884251 (by linarith) w011053
      _ = B.T.w857491 z.v463997 (B.T.w857491 a (B.T.w857491 (w236842 h) B.T.o)) := by
          rw [w357961.v556251.w571527 _ _ w011053, w357961.v556251.w571527 _ _ (B.T.w647272 _ _ w011053)]
      _ ≤ B.T.w857491 z.v463997 (B.T.w857491 a Λ) :=
          (w357961.v556251.w369498 _ (B.T.w647272 _ _ (B.T.w647272 _ _ w011053)) (B.T.w647272 _ _ w189081)).2
            ((w357961.v556251.w369498 _ (B.T.w647272 _ _ w011053) w189081).2 hΛ.1)
      _ ≤ B.T.w857491 z.v463997 (v.w893878 z).pt.1 :=
          (w357961.v556251.w369498 _ (B.T.w647272 _ _ w189081) hXC).2 w800715
  · calc B.T.w857491 z.v463997 (v.w893878 z).pt.1 ≤ B.T.w857491 z.v463997 (B.T.w857491 (-a) Λ) :=
          (w357961.v556251.w369498 _ hXC (B.T.w647272 _ _ w189081)).2 w974735
      _ ≤ B.T.w857491 z.v463997 (B.T.w857491 (-a) (B.T.w857491 (-w236842 h) B.T.o)) :=
          (w357961.v556251.w369498 _ (B.T.w647272 _ _ w189081) (B.T.w647272 _ _ (B.T.w647272 _ _ w011053))).2
            ((w357961.v556251.w369498 _ w189081 (B.T.w647272 _ _ w011053)).2 hΛ.2)
      _ = B.T.w857491 (z.v463997 + -a + -w236842 h) B.T.o := by
          rw [w357961.v556251.w571527 _ _ w011053, w357961.v556251.w571527 _ _ (B.T.w647272 _ _ w011053)]
      _ ≤ B.T.w857491 (-(2 * a + w236842 h)) B.T.o := w357961.v556251.w884251 (by linarith) w011053

end w920300.w196431.w270536
