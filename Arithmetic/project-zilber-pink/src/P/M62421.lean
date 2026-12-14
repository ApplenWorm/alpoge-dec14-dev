import P.M58032
import P.M94773
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def Poly (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ N, f N ≤ (N + 2) ^ e
theorem Poly.const (c : ℕ) : Poly fun _ => c :=
  ⟨c, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem Poly.v011996 : Poly fun N => N := ⟨1, fun N => by simp⟩
theorem Poly.mul {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N * h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem Poly.add {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N + h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem Poly.pow {f : ℕ → ℕ} (k : ℕ) : Poly f → Poly fun N => f N ^ k :=
  fun ⟨a, ha⟩ => ⟨a * k, fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem Poly.comp {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f (h N) := fun ⟨a, ha⟩ hh =>
  ((hh.add (.const 2)).pow a).imp fun _ hb N => (ha _).trans (hb N)

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]
def v722287 (K : Type) [Ring K] (x : κ → ℤ) : κ → K := fun k => x k
omit [DecidableEq κ] in
theorem w553470 (K : Type) [Ring K] {κ' : Type} (H : Matrix κ' κ ℤ) (x : κ → ℤ) :
    v722287 K (H *ᵥ x) = H.map (Int.cast : ℤ → K) *ᵥ v722287 K x := funext fun i => RingHom.map_mulVec (Int.castRingHom K) H x i
def w236842 (κ : Type) [Fintype κ] (X : ℕ) : ℕ := (Fintype.card κ).factorial * (X + 1) ^ Fintype.card κ
theorem w712704 (κ : Type) [Fintype κ] : Poly (w236842 κ) := (Poly.const _).mul ((Poly.v011996.add (.const 1)).pow _)

theorem proj (A : ι → κ → ℤ) (Q : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (X : ℕ) (hQ : Q.PosDef)
    (hE : ∀ i, ∃ y ∈ Submodule.span ℝ (Set.range fun i => v722287 ℝ (A i)), Q *ᵥ v722287 ℝ (A i) = w163463 E *ᵥ y)
    (hX : ∀ i j, |(E *ᵥ A i) ⬝ᵥ A j| ≤ X) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧ |D| ≤ w236842 κ X ∧
      (∀ i, H *ᵥ A i = D • A i) ∧ (∀ k, Hᵀ k ∈ Submodule.span ℤ (Set.range A)) ∧ (w163463 H)ᵀ * Q = Q * w163463 H ∧
      H * H = D • H ∧ (H * H).trace ≤ D ^ 2 * Fintype.card κ := by
  classical
  obtain ⟨σ, a, -, w217862, hli⟩ := exists_linearIndependent' ℝ fun i => v722287 ℝ (A i)
  have : Finite σ := hli.finite
  have : Fintype σ := Fintype.ofFinite σ
  have hc : Fintype.card σ ≤ Fintype.card κ := by simpa using hli.fintype_card_le_finrank
  let C : Matrix κ σ ℤ := of fun k j => A (a j) k
  let φ := Int.castRingHom ℝ
  have w086314 : ∀ y ∈ Submodule.span ℝ (Set.range fun i => v722287 ℝ (A i)), ∃ t, C.map φ *ᵥ t = y := fun y hy => by
    have : y ∈ LinearMap.range (C.map φ).mulVecLin := by
      rw [range_mulVecLin]
      exact w217862.symm.le hy
    exact this
  choose y hy hy' using hE
  choose t ht using fun j => w086314 _ (hy (a j))
  have h1 : Q * C.map φ = (E * C).map φ * (of t)ᵀ := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
    ext k j
    have := congrFun (hy' (a j)) k
    rw [← ht j] at this
    exact this
  have hQs : Qᵀ = Q := hQ.1.eq
  have hM : ((C.map φ)ᵀ * Q * C.map φ).PosDef := hQ.conjTranspose_mul_mul_same (mulVec_injective_iff.2 hli)
  obtain ⟨F, hF⟩ : ∃ F, F = E * C := ⟨_, rfl⟩
  rw [← hF] at h1
  obtain ⟨G, hG⟩ : ∃ G, G = Fᵀ * C := ⟨_, rfl⟩
  have h2 : (C.map φ)ᵀ * Q = of t * (F.map φ)ᵀ := by
    rw [← hQs, ← transpose_mul, h1, transpose_mul, transpose_transpose]
  have h3 : (C.map φ)ᵀ * Q * C.map φ = of t * G.map φ := by
    rw [h2, hG, Matrix.map_mul, Matrix.mul_assoc]
    rfl
  have hD : G.det ≠ 0 := fun h0 => by
    have := hM.det_pos.ne'
    rw [h3, det_mul, show (G.map φ).det = φ G.det from (φ.map_det G).symm, h0, map_zero, mul_zero] at this
    exact this rfl
  have h4 : C * G.adjugate * Fᵀ * C = G.det • C := by
    rw [Matrix.mul_assoc, ← hG, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have h5 : C * G.adjugate * Fᵀ * (C * G.adjugate * Fᵀ) = G.det • (C * G.adjugate * Fᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.smul_mul]
  have w387345 : ∀ {m n : Type} (Z : Matrix m n ℤ), (G.det • Z).map φ = (G.det : ℝ) • Z.map φ := fun Z => by
    ext i j
    simp [φ]
  refine ⟨C * G.adjugate * Fᵀ, G.det, hD, ?_, fun i => ?_, fun k => ?_, ?_, h5, ?_⟩
  · refine (Matrix.det_le (abv := AbsoluteValue.abs) (x := (X : ℤ) + 1) fun j j' => ?_).trans ?_
    · rw [hG, hF]
      exact (hX (a j) (a j')).trans (by linarith)
    · rw [nsmul_eq_mul, w236842]
      push_cast
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by linarith [X.cast_nonneg (α := ℤ)]) hc)
        (by positivity) (by positivity)
  · obtain ⟨s, hs⟩ := w086314 (v722287 ℝ (A i)) (Submodule.subset_span ⟨i, rfl⟩)
    have w911673 : v722287 ℝ ((C * G.adjugate * Fᵀ) *ᵥ A i) = (G.det : ℝ) • v722287 ℝ (A i) := by
      rw [w553470, ← hs, mulVec_mulVec, ← smul_mulVec, ← w387345, ← h4, Matrix.map_mul (M := C)]
      rfl
    funext k
    have := congrFun w911673 k
    simp only [v722287, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this
  · have : (C * G.adjugate * Fᵀ)ᵀ k ∈ LinearMap.range C.mulVecLin :=
      ⟨fun j => (G.adjugate * Fᵀ) j k, by rw [Matrix.mul_assoc]; rfl⟩
    rw [range_mulVecLin] at this
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨a j, rfl⟩) this
  · have w911673 : G.map φ * G.adjugate.map φ = (G.det : ℝ) • 1 := by
      rw [← Matrix.map_mul, mul_adjugate, w387345, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have h7 : G.adjugate.map φ * (F.map φ)ᵀ = (G.det : ℝ) • (((C.map φ)ᵀ * Q * C.map φ)⁻¹ * ((C.map φ)ᵀ * Q)) := by
      rw [← nonsing_inv_mul_cancel_left _ (G.adjugate.map φ * (F.map φ)ᵀ) hM.det_pos.ne'.isUnit, ← Matrix.mul_smul]
      congr 1
      rw [h3, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map φ), w911673, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    have w376869 : w163463 (C * G.adjugate * Fᵀ) = C.map φ * (G.adjugate.map φ * (F.map φ)ᵀ) := by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul]
      exact Matrix.map_mul (f := φ)
    have w004267 : (((C.map φ)ᵀ * Q * C.map φ)⁻¹)ᵀ = _ := hM.inv.1.eq
    rw [w376869, h7]
    generalize ((C.map φ)ᵀ * Q * C.map φ)⁻¹ = W at w004267
    simp only [transpose_mul, transpose_smul, transpose_transpose, hQs, w004267, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  · rw [h5, trace_smul, trace_mul_cycle, ← hG, mul_adjugate, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (sq_nonneg _)

def w091031 (κ : Type) [Fintype κ] (N : ℕ) : ℕ := w236842 κ (Fintype.card κ * (N * N))
theorem w947696 (κ : Type) [Fintype κ] : Poly (w091031 κ) := (w712704 κ).comp ((Poly.const _).mul (Poly.v011996.mul .v011996))
omit [DecidableEq κ] in
theorem w547074 {x y : κ → ℤ} {X Y : ℕ} (hx : ∀ k, |x k| ≤ X) (hy : ∀ k, |y k| ≤ Y) :
    |x ⬝ᵥ y| ≤ (Fintype.card κ * (X * Y) : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (hx k) (hy k) (abs_nonneg _) (Nat.cast_nonneg _)
  · simp

theorem v569334 (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |H i j| ≤ w091031 κ N ∧ |(D • 1 - H : Matrix κ κ ℤ) i j| ≤ w091031 κ N) ∧ Hᵀ = H ∧ (∀ i, H *ᵥ A i = D • A i) ∧
      ∀ k, H k ∈ Submodule.span ℤ (Set.range A) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5, w911673, -⟩ := proj A 1 1 _ .one
    (fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩, by rw [w163463, Matrix.map_one _ Int.cast_zero Int.cast_one]⟩)
    fun i j => by rw [one_mulVec]; exact w547074 (hA i) (hA j)
  have h7 : Hᵀ = H := by
    rw [Matrix.mul_one, Matrix.one_mul] at h5
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h5 i) j)
  have key : ∀ P : Matrix κ κ ℤ, Pᵀ = P → P * P = D • P → ∀ i j, |P i j| ≤ w091031 κ N := fun P p1 p2 i j => by
    have a1 : ∀ j, P i j * P i j ≤ D * P i i := fun j => by
      have := congrFun (congrFun p2 i) i
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
      rw [← this]
      have w042049 : ∀ k, P k i = P i k := fun k => congrFun (congrFun p1 i) k
      simp only [w042049]
      exact Finset.single_le_sum (f := fun k => P i k * P i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq.1 (by nlinarith [a1 i, a1 j, sq_nonneg (D - P i i)])).trans h2
  refine ⟨H, D, h1, fun i j => ⟨key H h7 w911673 i j, key _ (by rw [transpose_sub, transpose_smul, transpose_one, h7])
    (by simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, w911673, smul_sub, sub_self, sub_zero])
    i j⟩, h7, h3, fun k => h7 ▸ h4 k⟩

theorem w333840 (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (P : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |P i j| ≤ w091031 κ N) ∧ (∀ i k, A i ⬝ᵥ P k = 0) ∧ ∀ (K : Type) [Field K] (x : κ → K),
      (∀ i, v722287 K (A i) ⬝ᵥ x = 0) → (D : K) • x = ∑ k, x k • v722287 K (P k) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := v569334 A N hA
  refine ⟨D • 1 - H, D, h1, fun i j => (h2 i j).2, fun i k => ?_, fun K _ x hx => funext fun j => ?_⟩
  · rw [dotProduct_comm]
    show ((D • 1 - H : Matrix κ κ ℤ) *ᵥ A i) k = 0
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4, sub_self]
    rfl
  · have w911673 : ∀ z ∈ Submodule.span ℤ (Set.range A), v722287 K z ⬝ᵥ x = 0 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hx i
      | zero => simp [v722287, dotProduct]
      | add a b _ _ ha hb => rw [show v722287 K (a + b) = v722287 K a + v722287 K b from funext fun k => Int.cast_add _ _,
          add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [show v722287 K (c • a) = (c : K) • v722287 K a from funext fun k => Int.cast_mul _ _,
          smul_dotProduct, ha, smul_zero]
    have h7 := w911673 _ (h5 j)
    simp only [v722287, dotProduct, mul_comm _ (x _)] at h7
    have w376869 : ∀ k, H k j = H j k := fun k => congrFun (congrFun h3 j) k
    simp [v722287, Matrix.intCast_apply, mul_sub, w376869, h7, mul_comm]

theorem w811750 : w690693 := by
  intro κ _
  classical
  obtain ⟨e, he⟩ := (w947696 κ).add (w947696 (Option κ))
  refine ⟨e, fun ι N A b h => ?_⟩
  have h0 : (w091031 κ N : ℤ) + w091031 (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := w333840 A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := w333840 (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [v722287, dotProduct, hx]) none
      simp [v722287, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring

end w228282.w556393
