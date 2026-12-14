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

theorem w606511 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [w781849]
theorem w358414 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    w165934 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [w165934, ← pow_succ', coeff_X_pow]
theorem w408247 (u : ℤ) (e : ℕ) : w837720 ℚ (ev u e) = w781849 ((u : ℚ), 1) e := by
  ext k i
  simp [w837720, w781849]
theorem w325762 (n : ℕ) : w837720 ℚ (shift n) = w165934 X n n := by
  ext r i
  simp [w837720, w358414, apply_ite]
theorem w791793 (n e : ℕ) : w837720 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [w837720, trunc, apply_ite]
private theorem w876150 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem w770516 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [w781849] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem w695378 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert w876150 u n i using 2
  · simp [w781849]
  · simp [w781849, Matrix.mul_apply, trunc]
theorem w252765 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert w876150 u n (i + 1) using 1
  simp [w781849, Matrix.mul_apply, w358414, mul_sub, pow_succ, Matrix.intCast_apply]
theorem w342063 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).v663963 (w051120 R fun _ : Unit => j)).map c ≤ Z := by
  refine v747052.Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  have hsum : v089970 M.W c x = ∑ j, v089970 M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [w830422, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => v747052.Sub.v186788.1 (h j) (v747052.Sub.v501117.2
    ⟨_, v747052.Sub.w004256.1 (v747052.Sub.w942522.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem w007450 {K : Type} [Field K] {M : w322504.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (w264436 fun j : Fin n => U (j + (i + 1))).map (w165934 X n n) ≤
      w264436 fun j : Fin n => U (j + i) := by
  rw [v747052.Sub.w432579]
  rintro _ ⟨x, hx, rfl⟩
  refine (w904492.w380618 _ _).2 fun j => ?_
  simp only [w830422, w358414, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (w904492.w380618 _ x).1 hx ⟨r, by omega⟩

variable {A : v746865} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem w775813 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem w236813 (Γ : A.M.Sub (Fin e))
    (hlg : w322504.w553964 (w373349 (ev u e) Γ) = w322504.w553964 (w373349 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.w199037 ℓ (w373349 (ev u e) Γ)) ((A.w199037 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) (A.w199037 ℓ (w373349 (ev u e) Γ))) ≤
      n * A.w546686 ℓ (ev 0 e) Γ := by
  have hΓ := (A.w087250 ℓ Γ).1
  have hI := A.w087250 ℓ (w373349 (ev u e) Γ)
  have h0 := A.w087250 ℓ (w373349 (ev 0 e) Γ)
  refine (w001949 hI.1.1 ((A.pl ℓ).T.w944867 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [w868088 hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.w536965 ℓ _ _) (A.w536965 ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (w287448 (A.w391798 ℓ) hu (w770516 u) hΓ.2.1) le_sup_right)
      (sup_le (w287448 (A.w391798 ℓ) hu (fun k i => dvd_sub_comm.1 (w770516 u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact w924590.w895721 _ _ le_sup_left
theorem w137944 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (w513829 : w373349 (trunc ℤ n e) Γ ≤ H) :
    (A.w199037 ℓ Γ).map (ev u e) ≤ (A.w199037 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := w287448 (A.w391798 ℓ) (pow_ne_zero n hu) (w695378 u n)
    (A.w087250 ℓ Γ).1.2.1
  rw [w775813, ← v747052.Sub.v708928] at h
  exact h.trans (sup_le_sup_right (v747052.Sub.v146988 _
    ((A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone w513829))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (w577662 : ∀ i : ℕ, (A.pl ℓ).T.w857491 (i * padicValInt ℓ u) (A.w199037 ℓ (U i)) ≤ 𝔫)
include mono top w577662
theorem w062021 {H : A.M.Sub (Fin n)} (hN : w373349 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.w199037 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ w264436 fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, w904492.w800802]
  have h₀ : A.w199037 ℓ (F 0) ≤ 𝔫.v663963 (ev u n) := by
    rw [← v747052.Sub.v750146]
    refine (v747052.Sub.v146988 _ ((A.w199037 ℓ).monotone inf_le_right)).trans ?_
    rw [w983020]
    refine w342063 _ _ fun j => ?_
    rw [w606511, A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu), w775813]
    exact w577662 j
  have w424931 (i : ℕ) : (A.pl ℓ).T.w857491 (padicValInt ℓ u) (A.w199037 ℓ (F (i + 1))) ≤
      A.w199037 ℓ (F i) ⊔ 𝔫.v663963 (ev u n) := by
    rw [← A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (v047842 _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone ?_)
      rw [w325762]
      refine (v747052.Sub.v101918 _ _ _).trans (inf_le_inf ?_ (w007450 U n i))
      simpa only [w373349, w325762] using hN
    ·
      rw [← v747052.Sub.v750146, v747052.Sub.v708928]
      refine (w287448 (A.w391798 ℓ) (pow_ne_zero n hu) (t' := 0)
        (w252765 u) (A.w087250 ℓ _).1.2.1).trans ?_
      rw [v747052.Sub.w679744, bot_sup_eq, w775813]
      simpa only [top, v746865.w557385] using w577662 n
  have key := w601561 (H := fun i => A.w199037 ℓ (F i)) (fun i => (A.w087250 ℓ _).1)
    (fun i => (A.w199037 ℓ).monotone (inf_le_inf_left H (w904492.w096462 fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) w424931 n
  simp only [hFn, (A.w087250 ℓ _).2] at key
  rwa [w924590.v817723]
theorem w932121 {Γ : A.M.Sub (Fin e)}
    (hlg : w322504.w553964 (w373349 (ev u e) Γ) = w322504.w553964 (w373349 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (w513829 : w373349 (trunc ℤ n e) Γ ≤ H) (hN : w373349 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.w199037 ℓ (w373349 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      n * A.w546686 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  have hI := A.w087250 ℓ (w373349 (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.w199037 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.w857491 (n * padicValInt ℓ u) (A.w199037 ℓ (w373349 (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.w199037 ℓ H).map (ev u n)) 𝔫 := by
    refine (w924590.w473026 _ (sup_le ((w137944 ℓ hu w513829).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((v556251.w369498 _ hI.1.1 v556251.w909028).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, w924590.w513545 _ (by simpa only [top, v746865.w557385] using w577662 n)]
  refine le_trans ?_ (add_le_add (w236813 ℓ hu Γ hlg n) (w062021 ℓ hu mono top w577662 hN))
  rw [← add_assoc]
  gcongr
  exact (w924590.w668624 _ _ _ _).trans (add_le_add le_rfl hrel)

end w357961.w645948
