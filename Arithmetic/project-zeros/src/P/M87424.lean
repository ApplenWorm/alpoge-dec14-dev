module
public import P.M48227

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w620242 {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem w695910 {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem w990528 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    w741098 g (e + 1) * trunc K (e + 1) e = w271316 (g 1 0) (g 1 1) e * w741098 g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j) with hp
  have hL : (w741098 g (e + 1) * trunc K (e + 1) e) i j = (w881701 g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [w741098, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have w795580 : p.natDegree ≤ e - 1 := by
    have h0 : (w881701 g 0).natDegree ≤ 1 := by
      unfold w881701; compute_degree
    have h1 : (w881701 g 1).natDegree ≤ 1 := by
      unfold w881701; compute_degree
    calc p.natDegree ≤ (w881701 g 0 ^ (j : ℕ)).natDegree + (w881701 g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (w271316 (g 1 0) (g 1 1) e * w741098 g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, w271316, w741098, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, w695910 e i (g 1 1) (fun k => p.coeff k)]
  have w745081 : w881701 g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [w745081, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have w522194 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [w522194]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with w802658 | w582015
  · rw [w802658, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have w713276 : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, w713276⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem w096527 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    w194193 g q (e + 1) * w271316 (g 1 0) (g 1 1) e = w194193 g q e := by
  have h1 : IsUnit (w741098 g (e + 1)).det := isUnit_iff_ne_zero.2 (w879700 hg (e + 1))
  have h0 : IsUnit (w741098 g e).det := isUnit_iff_ne_zero.2 (w879700 hg e)
  have key : (w741098 g (e + 1))⁻¹ * w271316 (g 1 0) (g 1 1) e = trunc K (e + 1) e * (w741098 g e)⁻¹ := by
    calc (w741098 g (e + 1))⁻¹ * w271316 (g 1 0) (g 1 1) e
        = (w741098 g (e + 1))⁻¹ * w271316 (g 1 0) (g 1 1) e * (w741098 g e * (w741098 g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (w741098 g (e + 1))⁻¹ * (w271316 (g 1 0) (g 1 1) e * w741098 g e) * (w741098 g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (w741098 g (e + 1))⁻¹ * (w741098 g (e + 1) * trunc K (e + 1) e) * (w741098 g e)⁻¹ := by
          rw [w990528]
      _ = trunc K (e + 1) e * (w741098 g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold w194193
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, w620242 (Or.inr (Nat.le_succ e))]

theorem w131377 {K : Type} [Field K] {M : w322504.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (w194193 (w004295 s) q e) = (S.v663963 (w741098 (w004295 s) e)).map (trunc K q e) := by
  have hu : IsUnit (w741098 (w004295 s) e).det :=
    isUnit_iff_ne_zero.2 (w879700 (by rw [w554659]; exact one_ne_zero) e)
  unfold w194193
  rw [← v747052.Sub.v708928, v747052.Sub.w922803 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w088370 (𝔟 : w657597 M) (x : OnePoint (w637941 P)) (q : ℕ) :
    Monotone fun e => (Z.w682873 𝔟 e).map (w194193 (w004295 x) q e) := by
  have hg : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.w458811 𝔟 ((w004295 x) 1 0) ((w004295 x) 1 1) e
  calc (Z.w682873 𝔟 e).map (w194193 (w004295 x) q e)
      = ((Z.w682873 𝔟 e).map (w271316 ((w004295 x) 1 0) ((w004295 x) 1 1) e)).map
          (w194193 (w004295 x) q (e + 1)) := by
        rw [v747052.Sub.v708928, w096527 hg]
    _ ≤ (Z.w682873 𝔟 (e + 1)).map (w194193 (w004295 x) q (e + 1)) := v747052.Sub.v146988 _ hmul

theorem w910015 {𝔟 : w657597 M} (h : 𝔟.w015542) (x : OnePoint (w637941 P)) (q : ℕ) :
    Z.w331390 𝔟 x q ≤ (Z.w692982 𝔟).w324956 (w004295 x) q := by
  refine iSup_le fun e => ?_
  rw [w131377]
  unfold w657597.w324956
  exact le_iSup_of_le e (v747052.Sub.v146988 _ (v747052.Sub.v698166 _ ((Z.w516638 h).2.2.2 e)))

theorem w470873 (𝔟 : w657597 M) (x : OnePoint (w637941 P)) (q : ℕ) :
    Filter.Tendsto (fun e => w322504.w553964 (M := R) ((Z.w682873 𝔟 e).map (w194193 (w004295 x) q e)))
      Filter.atTop (nhds (w322504.w553964 (Z.w331390 𝔟 x q))) := by
  have hmono := Z.w088370 𝔟 x q
  have hle : ∀ e, (Z.w682873 𝔟 e).map (w194193 (w004295 x) q e) ≤ Z.w331390 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.w682873 𝔟 e).map (w194193 (w004295 x) q e)) e
  obtain ⟨b, hb, ht⟩ := w322504.w892116 _ hmono ⟨w322504.w553964 (Z.w331390 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact w322504.w367611.monotone (hle e)⟩
  have h1 : w322504.w553964 (Z.w331390 𝔟 x q) ≤ w322504.w553964 b := w322504.w367611.monotone (iSup_le hb)
  have h2 : w322504.w553964 b ≤ w322504.w553964 (Z.w331390 𝔟 x q) :=
    le_of_tendsto' ht fun e => w322504.w367611.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end w507421

end w883580.Field
