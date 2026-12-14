module
public import P.M68296
public import P.M50172
public import P.M29907
public import P.M52163
import P.M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem w427709 (J : ℕ) : w206254 J J = 1 := by
  ext r i
  simp [w206254, Matrix.one_apply, Fin.ext_iff]

theorem w486005 {J N : ℕ} (h : J ≤ N) : w206254 J (N + 1) = w206254 N (N + 1) * w206254 J N := by
  ext r i
  simp only [w206254, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem w329325 (N : ℕ) : w206254 N (N + 1) = w271316 (1 : ℤ) 1 N - w271316 (1 : ℤ) 0 N := by
  ext r i
  simp [w206254, w271316]

theorem w073068 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 𝔽 (s * t) = w837720 𝔽 s * w837720 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem w090305 (G : v897839 M) (N : ℕ) :
    (G.S N).map (w837720 𝔽 (w206254 N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (w837720 𝔽 (w271316 (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.w882422 N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (w837720 𝔽 (w271316 (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.w882422 N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : w837720 𝔽 (w206254 N (N + 1)) = w837720 𝔽 (w271316 (1 : ℤ) 1 N) - w837720 𝔽 (w271316 (1 : ℤ) 0 N) := by
    rw [w329325]
    ext r i
    simp [w837720]
  rw [hc]
  rw [v747052.Sub.v186788] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w234840]
  exact (G.S (N + 1)).1.sub_mem (h1 (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩)) (h0 (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))

theorem w876468 (G : v897839 M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (w837720 𝔽 (w206254 J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : w837720 𝔽 (w206254 J J) = 1 := by
      rw [w427709]
      ext r i
      simp [w837720, Matrix.one_apply]
    rw [h1, v747052.Sub.v117787]
  | succ N w368594 ih =>
    rw [w486005 w368594, w073068, ← v747052.Sub.v708928]
    exact (v747052.Sub.v146988 _ ih).trans (w090305 G N)

theorem w747015 {S S' : M.Sub ι} (h : S ≤ S') : v036057 b n E S ≤ v036057 b n E S' :=
  inf_le_inf_left _ ((v556251.w369498 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.w199037.monotone h))

theorem w697026 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((v036057 b n E (G.S (k + J))).map (w499676 (w630136 v P J) J (k + J)))
        (T.w857491 s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := w685572 v P J k
  have hle : v036057 b n E (G.S J) ≤ (v036057 b n E (G.S (k + J))).map (w499676 (w630136 v P J) J (k + J)) := by
    calc v036057 b n E (G.S J)
        = ((v036057 b n E (G.S J)).map (w206254 J (k + J))).map (w499676 (w630136 v P J) J (k + J)) := by
          rw [v747052.Sub.v708928, hRI, v747052.Sub.v117787]
      _ ≤ (v036057 b n E ((G.S J).map (w837720 𝔽 (w206254 J (k + J))))).map
            (w499676 (w630136 v P J) J (k + J)) :=
          v747052.Sub.v146988 _ (w738068 b hE hn _ _)
      _ ≤ (v036057 b n E (G.S (k + J))).map (w499676 (w630136 v P J) J (k + J)) :=
          v747052.Sub.v146988 _ (w747015 b (w876468 G J (k + J) (by omega)))
  have w800715 : ENNReal.ofReal (s * w322504.w553964 (G.S J)) ≤
      T.rel ((v036057 b n E (G.S (k + J))).map (w499676 (w630136 v P J) J (k + J))) (T.w857491 s (n.pow (Fin J))) := by
    rw [← w932980 b hE hn hon w425667 (G.S J) hs]
    exact w357961.w289466.w473026 _ hle _
  have w974735 : T.rel ((v036057 b n E (G.S (k + J))).map (w499676 (w630136 v P J) J (k + J)))
      (T.w857491 s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (v036057 b n E ((G.S (k + J)).map
      (w837720 𝔽 (w499676 (w630136 v P J) J (k + J))))) (T.w857491 s (n.pow (Fin J)))) ?_ ?_
    · rw [w932980 b hE hn hon w425667 _ hs]
      exact ENNReal.ofReal_ne_top
    · exact w357961.w289466.w473026 _ (w738068 b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * w322504.w553964 (G.S J) := mul_le_mul_of_nonneg_left (G.w649978 J) hs
    _ ≤ (ENNReal.ofReal (s * w322504.w553964 (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono w974735 w800715

end w883580.Field.w682013
