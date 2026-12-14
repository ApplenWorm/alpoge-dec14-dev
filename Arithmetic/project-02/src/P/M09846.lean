module
public import P.M69198
public import P.M13977
public import P.M00451

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace w979426

variable {S : w979426 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)}
  {n D k m N₀ : ℕ} {f : Fin m → K}

omit [NumberField F] in
private theorem w791320 (w217862 : Submodule.span F (Set.range f) = E) (a : Fin m) : f a ∈ E :=
  w217862 ▸ Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] in
private theorem w854663 (w217862 : Submodule.span F (Set.range f) = E) (x : Fin m → F) :
    ∑ a, x a • f a ∈ E :=
  Submodule.sum_mem _ fun a _ => E.smul_mem _ (w791320 w217862 a)

private theorem w808358 (hli : LinearIndependent F f)
    (w217862 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.v922057 E k)
    (hN : ∀ s ∈ S.v922057 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {x : Fin m → F} (hs : ∑ a, x a • f a ∈ S.v142819 E k l) (a : Fin m) :
    l.valuation F (N₀ * x a) ≤ 1 := by
  obtain ⟨c, hc, he⟩ := w616344 w217862 hf hN hs
  have h0 : ∑ b, ((N₀ : F) * x b - c b) • f b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, he, sub_self]
  rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 a)]
  exact hc a

theorem w809334 [Finite Φ] (hE : S.w026892 E k n D) (hli : LinearIndependent F f)
    (w217862 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.v922057 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.v922057 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.w931462 l ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).w475886 k f (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, l.valuation F (n.factorial * (N₀ : F) ^ n * r ^ (n - 1) * M a e) ≤ 1 := by
  have hfE := w791320 w217862
  have hreg : ∀ c a, (S.frame c).v024771 ((S.frame c).triv k (f a)) :=
    fun c a => (hE.isBounded c _ (hfE a)).1
  obtain ⟨c₀, hc₀⟩ := S.w749894 l
  have hn : 1 ≤ n := (S.frame c₀).v065462.trans_le (hE.degree_le c₀)
  let A : Matrix (S.w931462 l × Frame.w928043 m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).w475886 k f p.2.1.1 p.2.1.2 (f b)
  have hA : LinearIndependent F A.col := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft F F fun p => ((⟨c₀, hc₀⟩ : S.w931462 l), p)) ?_
    exact Frame.w829129 (hE.degree_le c₀)
      (fun a => hE.isBounded c₀ _ (hfE a)) hli fun b => Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨I, M, w091560, hM⟩ := w410515 (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, w091560, fun a e => ?_⟩
  set t : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with ht
  have hmem : ∑ b, (t * M b e) • f b ∈ S.v142819 E k l := by
    have key := w453483 hE w217862 hf hN₀ hN hr0 hr
      (w854663 w217862 fun b => M b e) ?_
    · simpa only [Finset.smul_sum, smul_smul] using key
    intro c hc γ hγ i hi
    rw [Frame.w328042 (hreg c) (hreg c)]
    have := (w564607 l _).1 (hM (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e)
    simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this
  have h := w808358 hli w217862 hf hN hmem a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  convert h using 2
  simp only [ht, Nat.add_sub_cancel, pow_succ]
  ring

private theorem w256574 (hE : S.w026892 E k n D) {c : Φ} (hc : S.w931462 l = {c})
    {W : ValuationSubring K} {y : K} {G : F[X][Y]} (hW : (S.frame c).w549286 l W y G)
    (hy : (S.frame c).v702672 1 y) {s : K} (hs : s ∈ E)
    (h : ∀ j < (S.frame c).v838020, ∀ i ≤ D + n,
      l.valuation F (((S.frame c).w021049 ((S.frame c).triv k s * y ^ j)).coeff i) ≤ 1) :
    s ∈ S.v142819 E k l := by
  refine ⟨hs, fun c' hc' => ?_⟩
  have hcc : c' = c := by rw [hc] at hc'; exact hc'
  rw [hcc]
  have hb := hE.isBounded c s hs
  refine hW.w101532 hb.1 fun j hj i => ?_
  by_cases hi : i ≤ D + n
  · exact h j hj i hi
  rw [coeff_eq_zero_of_natDegree_lt, map_zero]
  · exact zero_le_one
  have h1 := (hb.mul (hy.pow j)).w336522
  have h2 := hE.degree_le c
  omega

theorem w677176 (hE : S.w026892 E k n D) (hli : LinearIndependent F f)
    (w217862 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.v922057 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.v922057 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {c : Φ} (hc : S.w931462 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).w549286 l W y G) (hy : (S.frame c).v702672 1 y) :
    ∃ (j i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ e, j e < (S.frame c).v838020 ∧ i e ≤ D + n) ∧
      M * (Matrix.of fun e a => ((S.frame c).w021049 ((S.frame c).triv k (f a) * y ^ j e)).coeff (i e)) = 1 ∧
      ∀ a e, l.valuation F (N₀ * M a e) ≤ 1 := by
  have hfE := w791320 w217862
  have w745081 : ∀ (x : Fin m → F) (j i : ℕ),
      ((S.frame c).w021049 ((S.frame c).triv k (∑ a, x a • f a) * y ^ j)).coeff i =
        ∑ a, x a * ((S.frame c).w021049 ((S.frame c).triv k (f a) * y ^ j)).coeff i := by
    intro x j i
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_smul, smul_mul_assoc]
    rw [Frame.w382517 _ _ fun a _ => ((hE.isBounded c _ (hfE a)).mul (hy.pow j)).1,
      finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  let A : Matrix ((Fin (S.frame c).v838020) × Fin (D + n + 1)) (Fin m) F :=
    Matrix.of fun p a => ((S.frame c).w021049 ((S.frame c).triv k (f a) * y ^ (p.1 : ℕ))).coeff p.2
  have hA : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    by_contra hxa
    have hz : ∀ z : F, ∑ b, (z * x b) • f b ∈ S.v142819 E k l := by
      intro z
      refine w256574 hE hc hW hy (w854663 w217862 _) fun j hj i hi => ?_
      have h0 := congrFun hx (⟨j, hj⟩, ⟨i, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      rw [w745081]
      simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero, map_zero]
      exact zero_le_one
    obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
    have w452736 : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have h := w808358 hli w217862 hf hN (hz ((N₀ * x a * π)⁻¹)) a
    have w595136 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
    rw [show (N₀ : F) * ((N₀ * x a * π)⁻¹ * x a) = π⁻¹ by field_simp, map_inv₀, hπ] at h
    simp at h
  obtain ⟨I, M, w091560, hM⟩ := w410515 (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2, M, fun e => ⟨(I e).1.2, Nat.le_of_lt_succ (I e).2.2⟩, w091560,
    fun a e => w808358 hli w217862 hf hN
      (w256574 hE hc hW hy (w854663 w217862 fun b => M b e) fun j hj i hi => ?_) a⟩
  rw [w745081]
  have := (w564607 l _).1 (hM (⟨j, hj⟩, ⟨i, by omega⟩) e)
  simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this

end w979426

end w439130.w250134
