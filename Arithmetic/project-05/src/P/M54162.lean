module

public import P.M50779
public import P.M69789

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace w357961.w645948
open v747052 v747052.Sub v556251 w904492 v746865

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := w781849 (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := w165934 X n n

theorem w606511 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [w781849]
theorem w358414 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    w165934 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [w165934, ← pow_succ', coeff_X_pow]
theorem w408247 (u : ℤ) (e : ℕ) : w837720 ℚ (ev u e) = w781849 ((u : ℚ), 1) e := by
  ext k i
  simp [w781849]
theorem w325762 (n : ℕ) : w837720 ℚ (shift n) = w165934 X n n := by
  ext r i
  simp [w358414]
theorem w791793 (n e : ℕ) : w837720 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem w770516 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [w606511, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem w460930 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem w695378 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, w606511, trunc] using w460930 u n i
theorem w252765 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := w460930 u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, w606511, w358414, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem w342063 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).v663963 (w051120 R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : v089970 M.W c x = ∑ j, v089970 M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [w830422]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, w004256.1 (w942522.1 hx j hj), rfl⟩

theorem w007450 {K : Type} [Field K] {M : w322504.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (w264436 fun j : Fin n => U (j + (i + 1))).map (w165934 X n n) ≤ w264436 fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun r => ?_
  have e : (fun _ : Unit => v089970 M.W (w165934 (X : K[X]) n n) x r) =
      ∑ j, w165934 (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [w830422]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [w358414]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (w380618 _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : v746865} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem w775813 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem w236813 (Γ : A.M.Sub (Fin e)) (hlg : w322504.w553964 (w373349 (ev u e) Γ) = w322504.w553964 (w373349 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.w199037 ℓ (w373349 (ev u e) Γ)) ((A.w199037 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) (A.w199037 ℓ (w373349 (ev u e) Γ))) ≤ n * A.w546686 ℓ (ev 0 e) Γ := by
  have hΓ := (A.w087250 ℓ Γ).1
  refine (w001949 (A.w087250 ℓ _).1.1 ((A.pl ℓ).T.w944867 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [w868088 (A.w087250 ℓ _).1 (A.w087250 ℓ (w373349 (ev 0 e) Γ)).1
    (by rw [(A.w087250 ℓ _).2, (A.w087250 ℓ _).2, hlg]) (A.w536965 ℓ _ Γ) (A.w536965 ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (w287448 (A.w391798 ℓ) hu (w770516 u) hΓ.2.1) le_sup_right)
      (sup_le (w287448 (A.w391798 ℓ) hu (fun k i => dvd_sub_comm.1 (w770516 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.w895721 _ le_sup_left

theorem w137944 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (w513829 : w373349 (trunc ℤ n e) Γ ≤ H) :
    (A.w199037 ℓ Γ).map (ev u e) ≤ (A.w199037 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← w775813]
  refine (w287448 (A.w391798 ℓ) (pow_ne_zero n hu) (w695378 u n) (A.w087250 ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.v708928]
  exact v146988 _ ((A.w536965 ℓ _ Γ).trans ((A.w199037 ℓ).mono w513829))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (w577662 : ∀ i : ℕ, (A.pl ℓ).T.w857491 (i * padicValInt ℓ u) (A.w199037 ℓ (U i)) ≤ 𝔫)
include mono top w577662

theorem w062021 {H : A.M.Sub (Fin n)} (hN : w373349 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.w199037 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ w264436 fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, w800802, inf_top_eq]
  have low : (A.pl ℓ).T.w857491 (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [w775813, ← w557385, ← top]
    exact w577662 n
  have h := w601561 (H := fun i => A.w199037 ℓ (F i)) (Z := 𝔫.v663963 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.w087250 ℓ _).1)
    (fun i => (A.w199037 ℓ).mono (inf_le_inf_left H (w096462 fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.w087250 ℓ _).2, (A.w087250 ℓ _).2, last, ← w924590.v817723] at h
  ·
    refine ((A.w199037 ℓ).mono inf_le_right).trans (w122697.1 ?_)
    rw [w983020]
    refine w342063 _ _ fun j => ?_
    rw [w606511, A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu), w775813]
    exact w577662 j
  ·
    have pure := (A.w087250 ℓ (F (i + 1))).1
    rw [← A.w282760 ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (v047842 _ _ _).trans (sup_le_sup ((A.w536965 ℓ _ _).trans ((A.w199037 ℓ).mono ?_)) (w122697.1 ?_))
    · refine (v101918 _ _ _).trans (inf_le_inf hN ?_)
      rw [w325762]
      exact w007450 U n i
    · rw [Sub.v708928]
      refine (w287448 (A.w391798 ℓ) (pow_ne_zero n hu) (w252765 u) pure.2.1).trans ?_
      rwa [w679744, bot_sup_eq]

theorem w932121 {Γ : A.M.Sub (Fin e)} (hlg : w322504.w553964 (w373349 (ev u e) Γ) = w322504.w553964 (w373349 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (w513829 : w373349 (trunc ℤ n e) Γ ≤ H) (hN : w373349 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.w199037 ℓ (w373349 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      n * A.w546686 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  have low : (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← w557385, ← top]
    exact w577662 n
  have pure := (A.w087250 ℓ (w373349 (ev u e) Γ)).1
  have mid : (A.w199037 ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) (A.w199037 ℓ (w373349 (ev u e) Γ)) ≤
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.w199037 ℓ H).map (ev u n) :=
    sup_le ((w137944 ℓ hu w513829).trans_eq (sup_comm _ _))
      (((w369498 _ pure.1 w909028).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.w473026 mid 𝔫
  rw [w924590.w513545 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.w668624 _ _ 𝔫).trans (add_le_add (w236813 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (w062021 ℓ hu mono top w577662 hN)

end w357961.w645948
