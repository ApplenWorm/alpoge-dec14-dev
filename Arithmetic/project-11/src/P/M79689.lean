import P.M80614
import P.M42316

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial
open w357961.w560388.w846893.w360855 (w556696)

section Shift

variable {K : Type} [Field K]

private def w123471 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma w638572 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    w123471 h ≠ 0 := by
  have w759487 : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← w759487, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma w688073 {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (w123471 h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [w123471] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma w814447 (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((w439130.v896959.v574918.a : w439130.v896959.v574918 r), i), (w439130.v896959.v574918.c, i)] (w123471 h) =
        w298893 K d r h i := by
  have : (rename ![((w439130.v896959.v574918.a : w439130.v896959.v574918 r), i), (w439130.v896959.v574918.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (w439130.v896959.v574918.a, i), X (w439130.v896959.v574918.c, i) - X (w439130.v896959.v574918.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def w684311 (i : Fin d) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
  X (w439130.v896959.v574918.t, i) * X (w439130.v896959.v574918.a, i) + X (w439130.v896959.v574918.s, i) * (X
      (w439130.v896959.v574918.c, i) - X (w439130.v896959.v574918.a, i))

private lemma w300672 (i : Fin d) :
    (w684311 (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma w776330 (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (w439130.v896959.v574918 r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (w439130.v896959.v574918.c, i) ^ δ * w684311 i ^ G =
        w298893 K d r h i * Q₁ + X (w439130.v896959.v574918.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = w123471 h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using w556696 (w638572 h0) (w688073 hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((w439130.v896959.v574918.a : w439130.v896959.v574918 r), i), (w439130.v896959.v574918.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
    X (w439130.v896959.v574918.t, i) ^ (k : ℕ) * X (w439130.v896959.v574918.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (w439130.v896959.v574918.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (w439130.v896959.v574918.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, w684311, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have w568829 := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, w814447, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at w568829
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (w439130.v896959.v574918.t, i) ^ (k : ℕ) * X (w439130.v896959.v574918.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * w568829

private lemma w981334 (i : Fin d) :
    w906087 K d r 4 i = X (w439130.v896959.v574918.c, i) - (X (w439130.v896959.v574918.a, i) + X
        (w439130.v896959.v574918.b, i)) := by
  simp [w906087, w439130.v896959.rel]

private lemma w875536 (i : Fin d) :
    w906087 K d r 5 i =
      X (w439130.v896959.v574918.m, i) - (X (w439130.v896959.v574918.s, i) * X (w439130.v896959.v574918.b, i) + X
          (w439130.v896959.v574918.t, i) * X (w439130.v896959.v574918.a, i)) := by
  simp [w906087, w439130.v896959.rel]

theorem w082644 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (w439130.v896959.v574918 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (w439130.v896959.v574918.c, i) ^ δ * X (w439130.v896959.v574918.m, i) ^ G =
        w298893 K d r h i * Q₁ + X (w439130.v896959.v574918.c, i) ^ G * Q₂ + w906087 K d r 4 i * Q₃
            +
          w906087 K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := w776330 (r := r) h δ G i h0 hh
  let D : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (w439130.v896959.v574918.c, i) ^ δ * (X (w439130.v896959.v574918.m, i) ^ j *
        w684311 i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (w439130.v896959.v574918.c, i) ^ δ * (X (w439130.v896959.v574918.m, i) ^ j * w684311 (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((w300672 i).pow _))
  have w797783 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (w439130.v896959.v574918.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    w797783.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (w439130.v896959.v574918.m, i) : MvPolynomial (w439130.v896959.v574918 r × Fin d)
      K) (w684311 i) G
    rw [w981334, w875536]
    simp only [D, ← Finset.mul_sum]
    unfold w684311 at hsum hg ⊢
    linear_combination hsum - X (w439130.v896959.v574918.c, i) ^ δ * hg

end w403962.w278415
