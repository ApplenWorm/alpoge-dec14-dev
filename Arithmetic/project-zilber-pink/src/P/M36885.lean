import P.M04220

open scoped ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField

private abbrev v900797 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem w927279 {R : Type} [CommRing R] (a b : R) : v900797 (a * b) = v900797 a * v900797 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem w789710 {R : Type} [CommRing R] (a b : R) : v900797 (a + b) = v900797 a + v900797 b := by
  ext i j
  simp

private theorem w296820 (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527)
    {S S' : (A.v132842 ℓ).T.tov747052.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem w314277 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) (U : A.M.Sub Unit) :
    A.B.op ℓ (v900797 c) (A.B.w199037 ℓ U) ≤ A.B.w199037 ℓ U := by
  refine (A.B.w432884 ℓ _ U).trans ((A.B.w199037 ℓ).mono ?_)
  have e : v341367 (v900797 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (v747052.Sub.w605169 _ _ U).trans (v747052.Sub.v117787 U).le

private theorem w596997 (A : v166225) (ℓ : Nat.Primes) : A.B.w199037 ℓ (⊤ : A.M.Sub Unit) = (A.v132842 ℓ).T.o := by
  rw [A.B.w922226]
  exact (A.v132842 ℓ).w557385

private theorem w347604 (A : v166225) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.w199037 ℓ U ≤ (A.v132842 ℓ).T.o := by
  rw [← w596997 A ℓ]
  exact (A.B.w199037 ℓ).mono le_top

private theorem w741439 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) :
    A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o ≤ (A.v132842 ℓ).T.o := by
  rw [← w596997 A ℓ]
  exact w314277 A ℓ c ⊤

private theorem w397399 (A : v166225) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (v900797 (m : A.v129527)) (A.B.w199037 ℓ U) = A.B.w199037 ℓ U := by
  have e : v900797 (m : A.v129527) = w837720 A.v129527 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.w199037 ℓ U ∈ (A.v132842 ℓ).T.C Unit := (A.B.w087250 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have w573381 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.w687794, A.B.w282760 ℓ _ hC _ hm0, w573381, Nat.cast_zero]
  exact v556251.w033000 hC

private theorem w490425 (A : v166225) (ℓ : Nat.Primes) (c : A.v129527) {S : (A.v132842 ℓ).T.tov747052.Sub Unit}
    (h : S ≤ (A.v132842 ℓ).T.o) : A.B.op ℓ (v900797 c) S ≤ A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o :=
  w296820 A ℓ _ h

private theorem w827069 (A : v166225) (ℓ : Nat.Primes) (α β : A.v129527) (hαβ : w692859 ℓ α β)
    (Y Z : (A.v132842 ℓ).T.tov747052.Sub Unit) (hY : A.B.op ℓ (v900797 α) (A.v132842 ℓ).T.o ≤ Y)
    (w512847 : A.B.op ℓ (v900797 β) (A.v132842 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.w199037 ℓ U ≤ (A.B.w199037 ℓ U ⊓ Y) ⊔ (A.B.w199037 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.v129527) (W : (A.v132842 ℓ).T.tov747052.Sub Unit), A.B.op ℓ (v900797 c) (A.v132842 ℓ).T.o ≤ W →
      A.B.op ℓ (v900797 (d * c)) (A.B.w199037 ℓ U) ≤ A.B.w199037 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (w314277 A ℓ _ U) ?_
    rw [mul_comm, w927279, A.B.op_mul]
    exact (w490425 A ℓ c ((w314277 A ℓ d U).trans (w347604 A ℓ U))).trans hW
  calc A.B.w199037 ℓ U = A.B.op ℓ (v900797 (m : A.v129527)) (A.B.w199037 ℓ U) := (w397399 A ℓ m hm U).symm
    _ = A.B.op ℓ (v900797 (x * α) + v900797 (y * β)) (A.B.w199037 ℓ U) := by rw [← w789710, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z w512847))

private theorem w644560 (A : v166225) (ℓ : Nat.Primes) (α β : A.v129527) (hαβ : w692859 ℓ α β)
    (Y Z : (A.v132842 ℓ).T.tov747052.Sub Unit) (hY : A.B.op ℓ (v900797 α) (A.v132842 ℓ).T.o ≤ Y)
    (w512847 : A.B.op ℓ (v900797 β) (A.v132842 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) Y + (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) Z =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (Y ⊓ Z) := by
  have w391512 := (A.v132842 ℓ).T.w680505 (A := A.B.w199037 ℓ U) (B := A.B.w199037 ℓ U) (a := A.B.w199037 ℓ U ⊓ Y)
    (b := A.B.w199037 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.v132842 ℓ).T.w961613, (A.v132842 ℓ).T.w961613, sup_idem, inf_idem,
    (A.v132842 ℓ).T.w644840 (w827069 A ℓ α β hαβ Y Z hY w512847 U), zero_add] at w391512
  rw [w391512, ← (A.v132842 ℓ).T.w961613 (A.B.w199037 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem w238852 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : w692859 ℓ a b)
    (hc : w692859 ℓ a c) : w692859 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem w809473 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : w692859 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem w022926 : w506853 := by
  intro A ℓ k a Y X U w734129 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (Y v) =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (s.inf Y) ∧ A.B.op ℓ (v900797 (∏ v ∈ s, a v)) (A.v132842 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.v132842 ℓ).T.w644840 le_top], le_top⟩
    | insert v s w573381 ih =>
      have hcop : w692859 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => w238852 ℓ) (w809473 ℓ _)
          fun w hw => w734129 (fun e => w573381 (e ▸ hw))
      rw [Finset.sum_insert w573381, Finset.inf_insert, Finset.prod_insert w573381, ih.1]
      refine ⟨w644560 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [w927279, A.B.op_mul]
        exact (w296820 A ℓ _ (w741439 A ℓ _)).trans (hY v).1
      · rw [mul_comm, w927279, A.B.op_mul]
        exact (w296820 A ℓ _ (w741439 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.v132842 ℓ).T.w895721 _ (Finset.le_inf fun v _ => (hY v).2)

end w439130.w906888.w682013.v992012
