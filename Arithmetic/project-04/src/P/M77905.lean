import P.M45419
import P.M16563
import P.M27724

noncomputable section

open w439130.V.w052580

namespace w439130.w772194

namespace w533971

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w379107 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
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

def v996365 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem w970666 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ v996365 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem w034707 (Y : v827334 k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (w540563 Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have w721131 : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, w540563] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using w721131 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have w081051 : ∀ z, E z = 0 :=
    w970666 Y.x Y.w501751 E fun i => by simpa [hE, h0] using w721131 i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := w081051 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def w076949 (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem w726133 (T : Matrix (Fin n) (Fin n) K) : (w076949 T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [w076949, Matrix.submatrix]
  rfl

theorem w887663 {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    v015178 (w540563 x D') α = T.det * v015178 (w540563 x D) α := by
  have w841431 : (Matrix.of fun a b => w540563 x D' a (α b)) =
      w076949 T * Matrix.of fun a b => w540563 x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, w076949, w540563]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, w076949, w540563, hT]
  rw [v015178, v015178, w841431, Matrix.det_mul, w726133]

end w533971

open w533971

theorem w045858 : w666773 := by
  intro w854536 k K _ _ _ _ n Y hK
  classical
  obtain ⟨w988070, w218222⟩ := hK
  obtain ⟨w109557, hD0⟩ := w183720 w218222
  obtain ⟨α0, hα0⟩ := w379107 _ (w034707 Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * v015178 (w540563 Y.x w109557) p.2
  have w333658 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.w501751]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, w477261, w396909, hbasis, hdom⟩ := w854536 k K _ n z (0, α0) ⟨w988070, w218222⟩ w333658 hadj
  obtain ⟨D, hD⟩ := w183720 hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => w109557 j (ζ m.succ / ζ 0)
  have hT : ∀ j w, w109557 j w = ∑ m, T j m * D m w := fun j w => w959802 hbasis hD (w109557 j) w
  have w557112 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (w988070 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have w346771 := w887663 Y.x D w109557 T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (w477261 i)
  have w107972 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero w396909 w557112, ?_, ?_⟩
  · intro i
    rw [w107972, ← hc i]
    simp only [v137121, z, w346771, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).v731108 (T.det)⁻¹
    simp only [z, w346771] at h
    convert h using 1
    · funext i
      exact w107972 i
    · field_simp

end w439130.w772194
