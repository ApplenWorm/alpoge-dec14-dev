module
public import P.M81242
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix w439130.V w439130.V.w564828
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

namespace w277993

theorem w874242 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem w320696 (a : ℕ) : 2 * w353121 a 2 + 2 * w353121 a 1 ≤ w353121 a 3 := by
  unfold w353121
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem v986156 (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem w136259 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem w920146 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : v721114 X b P) :
    v721114 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem w973607 {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : w526300 P ≤ N) : v721114 X (size N) P := by
  obtain ⟨h2, hN⟩ := v986156 N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem w901092 {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ w526300 (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc w526300 (X i * X j : MvPolynomial σ ℤ) ≤ w526300 (X i : MvPolynomial σ ℤ) * w526300 (X j : MvPolynomial σ ℤ) :=
          w439130.w966260.w930355.w161731.w748342 _ _
      _ = 1 := by simp [X, w439130.w966260.w930355.w161731.w289370]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem w594278 {a X L k L' k' : ℕ} (h : 𝒢.w131981 a X L k) (ha : a ≤ L') (hL : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H w152520 hS => hH H w152520 (w920146 (by omega) (w666759 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem v013988 (x : z.A) : z.val x = z.φ x := by
  simp [v294081.val]

theorem v767216 : z.val 0 = 0 := by
  simpa using v013988 z 0

theorem v511997 : z.val 1 = 1 := by
  simpa using v013988 z 1

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := v013988 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [v013988 z ⟨x, hx⟩, v013988 z ⟨y, hy⟩] using this

theorem v122144 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := v939105 z hx hx'
  rw [mul_inv_cancel₀ h0, v511997] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem w307300 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have w573381 : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact v013988 z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, w573381, w573381, w573381, Matrix.map_mul]

end

theorem w268920 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end w277993

open w277993 in
theorem w821777 : w277993 := by
  intro hR w149453 F _ _ 𝒢 a X L κ _ _ t v w924505 hU w736018 w513829
  obtain ⟨hs, w073567, hX, -⟩ := id w924505
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := w320696 a
  have w571228 := w874242 a (show 2 ≤ 3 by omega)
  have w184400 := w874242 a (show 0 ≤ 3 by omega)
  have w348897 : 1 ≤ w353121 a 2 := Nat.one_le_pow _ _ (by positivity)
  have w231916 : 𝒢.w131981 a X L 2 := w594278 𝒢 w924505 w073567 (by omega)
  have w261063 : 𝒢.w131981 a X L 0 := w594278 𝒢 w924505 w073567 (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.w799124 X L₀ f → 𝒢.w799124 X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have w846707 : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, v767216])
  have w132991 : ∀ k, 𝒢.w799124 X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) w261063 (ht k).1).2
  have hvt : ∀ b k, 𝒢.w799124 X (L + w353121 a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) w231916 (ht k).1 (fun i => w736018.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with w357003
  have w015760 : ∀ b k, 𝒢.w799124 X (L + w353121 a 2 + w353121 a 1) (M b k) := by
    intro b k
    have w350689 : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + w353121 a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos w350689 : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (w132991 k)])
      (w973607 hX (w901092 0 1).1 ((w901092 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have w887122 : 𝒢.w131981 a X (L + w353121 a 2 + w353121 a 1) 2 := w594278 𝒢 w924505 (by omega) (by omega)
  obtain ⟨-, w267102, w081837⟩ := (w149453 F 𝒢 a X _ w887122).2.1 κ M hcard w015760
  have w590399 : IsUnit M.det := isUnit_iff_ne_zero.mpr w513829
  have w573474 : M.map 𝒢.z.val = w544777 (𝒢.z.val ∘ t) (𝒢.w581994 v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, w544777, Germ.w581994, Function.comp, id, div_eq_mul_inv]
    rw [v939105 _ (hvt b k).1 (w132991 k).1, v122144 _ (ht k).1.1 (w132991 k).1 (w846707 k)]
  have w313712 : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← w307300 _ _ _ (fun i j => (w015760 i j).1) (fun i j => (w267102 i j).1), Matrix.mul_nonsing_inv _ w590399]
    exact Matrix.map_one _ (v767216 _) (v511997 _)
  have w552294 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det w313712
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have w637352 : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have w230514 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (w846707 k)]
    rw [hv', w268920]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [w230514 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ w590399, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (w267102 i b), by rw [w081837, w573474], by rwa [← w573474], ⟨?_, fun i j => ?_⟩,
    w637352, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [w268920, w637352, Derivation.zero_apply] at h
    simpa [w846707 k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : v721114 X (size (L + w353121 a 2 + w353121 a 1 + w353121 a 2)) Q := by
      refine w973607 hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (w901092 _ _).1))
        ((w439130.w966260.w930355.w161731.w856059 _ _).trans
          ((Finset.sum_le_sum fun b _ => (w901092 _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + w353121 a 2 + w353121 a 1 + w353121 a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := w136259 a; omega)
      (by rintro (b | b); exacts [w267102 i b, mono (by omega) (w736018.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have w225853 : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, w637352 k j, w637352 i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, w637352]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := w225853 j
      rw [← hc, w268920] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ w590399, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end w439130.V.w121505
