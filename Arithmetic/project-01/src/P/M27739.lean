import P.M91906
import P.M77905
import P.M21483

noncomputable section

open w439130.V.w052580 w439130.w772194.w533971 w439130.w772194.w015177

namespace w439130.w772194.v795747

namespace w151712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w909421 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem w400900 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    v015178 (w137285 ω ε D') α = T.det * v015178 (w137285 ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have w841431 : (Matrix.of fun a b => w137285 ω ε D' a (α b)) =
      w076949 T * Matrix.of fun a b => w137285 ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, w076949, w137285]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, w076949, w137285, hD']
  rw [v015178, v015178, w841431, Matrix.det_mul, w726133]

variable [CharZero k]

theorem w262125 (w854536 : w365929) (Y : v827334 k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : w502629 k K n)
    (w159613 : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, v015178 (w137285 ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      w919137 Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨w988070, w218222⟩ := hK
  obtain ⟨w109557, hD0⟩ := w183720 w218222
  obtain ⟨α0, hα0⟩ := w159613 w109557 (w909421 hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * v015178 (w137285 ω ε w109557) p.2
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
  have w346771 := w400900 ω ε D w109557 T hT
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

theorem w930664 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    w733592.v882934 D z • w172914 k n ξ = (∏ i, z i)⁻¹ • w172914 k n z := by
  rw [w147676 hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [w733592.v882934, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem w683814 {Y₀ Y : v827334 k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : w502629 k K n) (hML : w446186 Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : w919137 Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : w884518 k Y.x ξ ((r + 1) * m) j w) : w015583 g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, w286148, -⟩ := hN
  set T : w187923 k K n m := PiTensorProduct.tprod K fun _ : Fin m => w172914 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (w119602 hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have w313712 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have w713276 : e i₀ ≠ 0 := fun h => by simp [h] at w313712
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := w295395 hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c w515693 w643909 using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have w731079 : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (w515693 α)
  have w036682 : e i₀ * ζ = C * Y.x b ^ (r + 1) * w733592.v882934 D z := by
    rw [← w286148 i₀]
    simp only [v137121, w643909, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • w172914 k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • w172914 k n z := by
    rw [w036682, mul_smul, w930664 hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one w313712) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ w313712 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have w728137 : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : w187923 k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem w731079 m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • w172914 k n ξ : w187923 k K n m) := by
    rw [w728137, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero w713276 hζ)), one_smul]
  rw [h1, hW, w728137, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ w713276
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end w151712

open w151712

theorem w399666 : w286461 := by
  intro w854536 k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := w262125 w854536 Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => w683814 hK hML hN hjm hw hS⟩

end w439130.w772194.v795747
