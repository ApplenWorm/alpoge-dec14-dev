import P.M33250
import P.M85116

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w368945 {n : ℕ} (E : Fin n → Derivation k K K) : Fin (n + 1) → w849910 k K :=
  Fin.cons (0, 1) fun j => (E j, 0)

theorem w887466 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, v015178 B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, w217862, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, w217862, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

theorem w477934 {n P : ℕ} (v : Module.Basis (Fin (n + 1)) K (w849910 k K))
    (ω : Fin P → Module.Dual K (w849910 k K)) (E : Fin n → Derivation k K K)
    (α : Fin (n + 1) → Fin P) :
    v015178 (w137285 (fun a => (ω a).comp (LinearMap.inl K _ _)) (fun a => ω a (0, 1)) E) α =
      (Matrix.of fun i m => v.repr (w368945 E i) m).det *
        (Matrix.of fun m c => ω (α c) (v m)).det := by
  rw [← Matrix.det_mul]
  unfold v015178
  congr 1
  ext i c
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have h : ∀ w : w849910 k K, ω (α c) w = ∑ m, v.repr w m * ω (α c) (v m) := by
    intro w
    conv_lhs => rw [← v.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [← h]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [w137285, w368945]
  · simp [w137285, w368945]

theorem w122376 {n : ℕ} (v : Module.Basis (Fin (n + 1)) K (w849910 k K))
    (w573381 : v 0 = (0, 1)) (E : Fin n → Derivation k K K) :
    (Matrix.of fun i m => v.repr (w368945 E i) m).det =
      (Matrix.of fun j m => v.repr (E j, 0) m.succ).det := by
  have h0 : v.repr ((0, 1) : w849910 k K) = Finsupp.single 0 1 := by
    rw [← w573381, Module.Basis.repr_self]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0, Matrix.submatrix, w368945]

theorem w179630 {n : ℕ} (E : Fin n → Derivation k K K) (z ζ u μ : Fin n → K)
    (hE : ∀ j m, E j (z m) / ζ m = E j (u m) / u m * μ m) :
    (Matrix.of fun j m => E j (z m) / ζ m).det = w733592.v882934 E u * ∏ m, μ m := by
  have : (Matrix.of fun j m => E j (z m) / ζ m) =
      (Matrix.of fun j m => E j (u m) / u m) * Matrix.diagonal μ := by
    ext j m
    simp [Matrix.mul_diagonal, hE]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem w256795 {Y : v827334 k K} {O : ValuationSubring K}
    (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin (Y.M + 1)} (hb : ∀ i, Y.x i / Y.x b ∈ O)
    {w : K} (hw : w ∈ Y.w667821 b) : w ∈ O := by
  unfold v827334.w667821 at hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | algebraMap r => exact hO r
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

theorem w109721 {Y : v827334 k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    (hch : ∀ w ∈ Y.w667821 b, w ∈ O) :
    ∃ q : PrimeSpectrum (Y.w667821 b), q.asIdeal.IsMaximal ∧
      ∀ t : Y.w667821 b, t ∉ q.asIdeal → O.valuation (t : K) = 1 := by
  let f : Y.w667821 b →+* O :=
    { toFun := fun t => ⟨t, hch t t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let p := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hp : p ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.w667821 b) ∈ p := h ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨M, hM, w729626⟩ := Ideal.exists_le_maximal p hp
  refine ⟨⟨M, hM.isPrime⟩, hM, fun t ht => ?_⟩
  have htp : f t ∉ IsLocalRing.maximalIdeal O := fun h => ht (w729626 (Ideal.mem_comap.2 h))
  rw [ValuationSubring.valuation_lt_one_iff] at htp
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hch _ t.2)) (not_lt.mp htp)

theorem w078899 {O : ValuationSubring K} {w : K} (hw : w ∈ O) (hw' : w⁻¹ ∈ O)
    (h0 : w ≠ 0) : O.valuation w = 1 := by
  let u : Oˣ :=
    ⟨⟨w, hw⟩, ⟨w⁻¹, hw'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
  exact O.valuation_unit u

theorem w937872 {Y : v827334 k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.w667821 b)} (hch : ∀ w ∈ Y.w667821 b, w ∈ O)
    (hq : ∀ t : Y.w667821 b, t ∉ q.asIdeal → O.valuation (t : K) = 1) {w : K}
    (hw : w ∈ Y.w461946 b q) : w ∈ O := by
  obtain ⟨s, hs, w221939⟩ := hw
  have hs1 := hq s hs
  have hs0 : (s : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [this]
  refine O.mul_mem _ _ (hch _ w221939) ?_
  rw [← O.valuation_le_one_iff, map_inv₀, hs1, inv_one]

theorem w187898 {Y : v827334 k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)}
    {w : K} (hw : w ∈ Y.w461946 b q) : ∃ u : K, (u = w ∨ u = w + 1) ∧ u ≠ 0 ∧
      u ∈ Y.w461946 b q ∧ u⁻¹ ∈ Y.w461946 b q := by
  obtain ⟨s, hs, w221939⟩ := hw
  have key : ∀ (u : K) (t : Y.w667821 b), (s : K) * u = t → t ∉ q.asIdeal →
      u ≠ 0 ∧ u ∈ Y.w461946 b q ∧ u⁻¹ ∈ Y.w461946 b q := by
    intro u t hu ht
    have w846707 : (t : K) ≠ 0 := fun h => ht (by
      rw [show t = 0 from Subtype.ext h]
      exact q.asIdeal.zero_mem)
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact w846707 hu.symm
    refine ⟨hu0, ⟨s, hs, by rw [hu]; exact t.2⟩, ⟨t, ht, ?_⟩⟩
    rw [← hu, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    exact s.2
  let r : Y.w667821 b := ⟨(s : K) * w, w221939⟩
  by_cases hr : r ∈ q.asIdeal
  · refine ⟨w + 1, Or.inr rfl, key (w + 1) (r + s) (by simp [r, mul_add]) ?_⟩
    intro h
    exact hs (by simpa using q.asIdeal.sub_mem h hr)
  · exact ⟨w, Or.inl rfl, key w r rfl hr⟩

end w439130.w772194.v795747.w337283
