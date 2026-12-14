module
public import P.M70934
public import P.M32122
public import P.M23825

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace w979426

variable {S : w979426 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem w431697 (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem w112351 (hE : S.w026892 E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).w021049 ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.v142819 E k l := by
  refine v903242.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.w576185 (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.w071165 (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (w431697 _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem w102767 [Finite Φ] (hE : S.w026892 E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).w021049 ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := v782938 (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.w444527 (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem w834334 {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.v142819 E k l) {c : Φ}
    (hc : c ∈ S.w931462 l) {s : K} (hs : s ∈ S.v142819 E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).w475886 k b γ i s) ≤ 1 := by
  classical
  have w890153 := (v903242.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).v942309 l := fun a => by
    rw [← map_smul]; exact (v903242.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).v942309 l :=
    mul_mem w890153 (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.w475886, hxw, Frame.w071165 (Frame.w205679 hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (w431697 _) _) (Frame.w852257 hxi i)

theorem w999508 [Finite Φ] (hE : S.w026892 E k n D) (hB : n * D ≤ B) (w639603 : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.w404215 v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).w475886 k b γ i s) ≤ w283597 B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have w700477 : ∀ a, (S.frame c).v702672 D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (w639603 a)
  have hu : (S.frame c).v702672 B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.w435129 w700477 γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have w728137 : (S.frame c).v232916 v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.w135113 _ _).trans ?_
    calc ∏ a, (S.frame c).v232916 v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.v468008 _) fun a _ => ?_
          rw [Frame.w459205]
          exact pow_le_pow_left₀ (Frame.v468008 _) ((w126231 hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).v232916 v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.w707135 _ _).trans
      (mul_le_mul (w126231 hc s) w728137 (Frame.v468008 _) (v466085 s))
  have h0 : 0 ≤ w283597 B := zero_le_one.trans (w571123 B)
  have w795580 : ((S.frame c).v838020 : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.w519565 i).trans ?_
  calc w283597 B * (S.frame c).v838020 * (S.frame c).v232916 v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ w283597 B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w795580 h0) hsup (Frame.v468008 _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end w979426

end w439130.w250134
