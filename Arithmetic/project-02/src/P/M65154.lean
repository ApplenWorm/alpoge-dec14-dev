import P.M46407

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w539729

theorem w378541 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem w906252 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem w556850 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    w904492.w781849 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • w904492.v724479 R e i := by
  ext x c
  simp [w904492.w781849, w904492.v724479, Matrix.sum_apply, Fin.val_inj]

theorem w874540 {K : Type} [Field K] {M : w322504.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (w904492.w264436 V).map (w904492.v724479 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (w904492.w380618 V x).1 hx i
  convert hx' using 1
  funext k
  simp [w830422, w904492.v724479, Fin.val_inj]

variable (A : v166225) (ℓ : Nat.Primes)

theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527) {S S' : (A.v132842 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem w548138 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.v129527) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.w199037 ℓ S) ≤ (A.v132842 ℓ).T.o := by
  refine (A.B.w432884 ℓ t S).trans ?_
  rw [← (A.v132842 ℓ).w557385, ← A.B.w922226]
  exact (A.B.w199037 ℓ).mono le_top

theorem w881688 (a : A.v129527) (V : A.M.Sub Unit) : V.map (v341367 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : v089970 A.M.W (v341367 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [w830422]
  rw [e]
  exact V.1.smul_mem _ hx

end w539729

open w539729 in
theorem w578580 : ∀ (h : w250124), w539729 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.w199037 ℓ ((E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.v132842 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.v129527 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.v129527 := fun i => w904492.v724479 A.v129527 (j + 1) i * w904492.w741098 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.w199037 ℓ (E.w915440 (j + 1))) ≤ A.B.w199037 ℓ (V i) := by
    intro i
    refine (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono ((v747052.Sub.v146988 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.v129527 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (w904492.v724479 A.v129527 (j + 1) i).map (algebraMap A.v129527 A.F) = w904492.v724479 A.F (j + 1) i := by
      ext x c
      simp [w904492.v724479, apply_ite (algebraMap A.v129527 A.F)]
    have ht : v341367 (C i) * w904492.w741098 !![1, -(s : A.F); 0, 1] (j + 1) = w904492.v724479 A.F (j + 1) i := by
      rw [v341367, Matrix.map_mul, hc, w904492.w902598, Matrix.mul_assoc, ← w904492.w582074, hg, w904492.w593872,
        Matrix.mul_one]
    rw [v747052.Sub.v708928, ht]
    exact w874540 _ i
  have w000881 : w837720 A.v129527 (w645948.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : w904492.w741098 !![1, -s; 0, 1] (j + 1) * w904492.w741098 g (j + 1) = 1 := by
      rw [← w904492.w582074]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, w904492.w593872]
    have h0 : w837720 A.v129527 (w645948.ev 0 (j + 1)) = w904492.w781849 ((0 : A.v129527), 1) (j + 1) := by
      simpa [w837720] using w904492.w805920 (Int.castRingHom A.v129527) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc w837720 A.v129527 (w645948.ev 0 (j + 1))
        = w904492.w781849 ((0 : A.v129527), 1) (j + 1) * w904492.w741098 !![1, -s; 0, 1] (j + 1) * w904492.w741098 g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = w904492.w781849 (-s, 1) (j + 1) * w904492.w741098 g (j + 1) := by
          rw [w904492.w911748]
          simp
      _ = _ := by
          rw [w556850, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, w378541]
  have key : (A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.w687794, w000881]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.w199037 ℓ (E.w915440 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.v129527)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((w296820 A ℓ _ (coef i)).trans ((A.B.w432884 ℓ _ _).trans
        ((A.B.w199037 ℓ).mono ((w881688 A _ _).trans (w560912.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, w906252, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (w296820 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact w548138 A ℓ _ _
  have e0 : (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j) = (E.w915440 (j + 1)).map (w837720 A.F (w645948.ev 0 (j + 1))) := by
    rw [w982506.w423134 E.tov999155 h₀ j]
    congr 1
    simpa [w837720] using (w904492.w805920 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j))) Y
      ≤ (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j)))
          ((A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) +
        (A.v132842 ℓ).T.rel ((A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) Y :=
        w924590.w668624 _ _ _ _
    _ = A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) := by
        rw [(A.v132842 ℓ).T.w644840 key, add_zero, e0]
        rfl

end w439130.w906888.v602443.w237942
