import P.M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

private theorem w378541 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem w906252 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem w556850 {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    w904492.w781849 (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • w904492.v724479 R e i := by
  ext x c
  simp [w904492.w781849, w904492.v724479, Matrix.sum_apply, Fin.val_inj]

private theorem w874540 {K : Type} [Field K] {M : w322504.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (w904492.w264436 V).map (w904492.v724479 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (w904492.w380618 V x).1 hx i
  convert hx' using 1
  funext k
  simp [w830422, w904492.v724479, Fin.val_inj]

variable (A : v166225) (ℓ : Nat.Primes)

private theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527) {S S' : (A.v132842 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem w548138 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.v129527) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.w199037 ℓ S) ≤ (A.v132842 ℓ).T.o := by
  refine (A.B.w432884 ℓ t S).trans ?_
  rw [← (A.v132842 ℓ).w557385, ← A.B.w922226]
  exact (A.B.w199037 ℓ).mono le_top

private theorem w881688 (c : A.v129527) (V : A.M.Sub Unit) : V.map (v341367 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : v089970 A.M.W (v341367 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [w830422]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem w194643 (c : A.v129527) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V) ≤ A.B.w199037 ℓ V :=
  (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono (w881688 A _ _))

private theorem w912239 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.v129527)) (A.B.w199037 ℓ V) = A.B.w199037 ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.v129527)) = w837720 A.v129527 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have w573381 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.w687794, A.B.w282760 ℓ _ (A.B.w087250 ℓ V).1.1 _ hm0, w573381, Nat.cast_zero,
    v556251.w033000 (A.B.w087250 ℓ V).1.1]

private theorem w905980 (c d : A.v129527) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.v129527) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.w199037 ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.v129527)) (A.B.w199037 ℓ V)) := by rw [w912239 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.v129527)) (A.B.w199037 ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.w199037 ℓ V) := by rw [← w906252, mul_comm, h]

theorem w459339 : w065974 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.v129527 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with w512847
  set g : Matrix (Fin 2) (Fin 2) A.v129527 := !![1, (N v : A.v129527); 0, 1] with hg
  set w201609 : Fin e → Matrix Unit (Fin e) A.v129527 := fun i => w904492.v724479 A.v129527 e i * w904492.w741098 g e with hCf
  have hG : C.E.w915440 e ≤ (w904492.w264436 fun j : Fin e => Z j).map (w904492.w741098 (w837720 A.F (w353126.v272779 (N v))) e) := by
    have h0 : C.E.w915440 e ≤ (w904492.w264436 fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (w904492.w741098 (C.E.g v) e) :=
      iInf_le (fun w => (w904492.w264436 fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (w904492.w741098 (C.E.g w) e)) v
    rwa [C.E.cast v, C.w858857 v, C.w501155 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (w201609 i) (A.B.w199037 ℓ (C.E.w915440 e)) ≤ A.B.w199037 ℓ (Z i) := by
    intro i
    refine (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono ((v747052.Sub.v146988 _ hG).trans ?_))
    have hgn : w837720 A.F (w353126.v272779 (N v)) * g.map (algebraMap A.v129527 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, w837720, w353126.v272779, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (w904492.v724479 A.v129527 e i).map (algebraMap A.v129527 A.F) = w904492.v724479 A.F e i := by
      ext x c
      simp [w904492.v724479, apply_ite (algebraMap A.v129527 A.F)]
    have ht : v341367 (w201609 i) * w904492.w741098 (w837720 A.F (w353126.v272779 (N v))) e = w904492.v724479 A.F e i := by
      rw [v341367, Matrix.map_mul, hc, w904492.w902598, Matrix.mul_assoc, ← w904492.w582074, hgn, w904492.w593872,
        Matrix.mul_one]
    rw [v747052.Sub.v708928, ht]
    exact w874540 _ i
  have w000881 : w904492.w781849 (s, (Q : A.v129527)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.v129527) ^ (e - 1 - i)) * w201609 i := by
    have h1 : w904492.w741098 !![1, -(N v : A.v129527); 0, 1] e * w904492.w741098 g e = 1 := by
      rw [← w904492.w582074]
      have : g * !![1, -(N v : A.v129527); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, w904492.w593872]
    calc w904492.w781849 (s, (Q : A.v129527)) e
        = w904492.w781849 (s, (Q : A.v129527)) e * w904492.w741098 !![1, -(N v : A.v129527); 0, 1] e * w904492.w741098 g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = w904492.w781849 (u, (Q : A.v129527)) e * w904492.w741098 g e := by
          rw [w904492.w911748]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [w556850, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, w378541]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have w672386 : ∀ i : ℕ, ((m ^ i : ℕ) : A.v129527) * (u ^ i * (Q : A.v129527) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.v129527) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [w000881]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.w199037 ℓ (C.E.w915440 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.v129527)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))
  rw [A.B.op_mul]
  refine (w296820 A ℓ _ (coef i)).trans ?_
  rw [w905980 A ℓ _ _ (hm' i) (w672386 i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [w906252, A.B.op_mul]
    refine le_sup_of_le_left ((w296820 A ℓ _ (w194643 A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.w199037 ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.v129527) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, w906252, A.B.op_mul]
    exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))

end w439130.w906888.w682013.v992012
