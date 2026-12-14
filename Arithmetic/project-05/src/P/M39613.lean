module
public import P.M62262
public import P.M67440
public import P.M49423

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Polynomial w351061 w439130.V.w618655 w804548

variable {F : Type} [Field F] [NumberField F]

private lemma w989047 {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma w548886 {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (w358853 : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) w358853
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (w989047 hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (w989047 hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (w989047 hw ha)))

private lemma w288421 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.w397981 g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.v707039 le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.v904578 (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.v904578 (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.v904578 h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem w313472 : w538452 := by
  classical
  intro G G' hL w967068 hNe w828635 hDiv w482502 w316529 g F _ _ d f β i P Q hd hf hβ hi w022361 hPQ hcop
  have hG := hL.1
  set T := w754557 (f.w633258 β i) with w921673
  set B := w754557 (f.w014778 i 1) with w575850
  obtain ⟨w789912, w287275⟩ := w828635 g F d f β i hf hβ hi
  have hPb : w499515 (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) w789912 w022361 ⟨Q, hPQ⟩
  have hQb : w499515 (G (G (G g))) Q :=
    w316529 (G (G g)) F P Q w022361.ne_zero hPb (hPQ ▸ w789912.mono (hG.w016201 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    w482502 (G (G (G g))) F P Q (hPb.mono (hG.w016201 1 _)) hQb hcop
  obtain ⟨w188269, w₂, hu₂, hw₂, hb₂⟩ := w482502 (G g) F T B w789912 w287275 (w514345 f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.w324033 hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, w188269, w₂]
  have hp : ∀ j, w499515 K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact w287275.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun w648164 => (p w648164.1).coeff w648164.2
  have w485231 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have w431962 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, w393154⟩ := w967068 F Y K w431962
  refine ⟨S, ?_, fun v w573381 a ha hPa w034740 => ?_⟩
  · calc w698540 S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast w288421 hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (w393154 v w573381 _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    w548886 hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have w553500 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have w674354 : v.valuation F (B.eval a) = 1 :=
    w548886 hb₂ (hint 4) (hint 5) (hint 1) ha (w553500 ▸ hPa)
  have hx := w824592 F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, w575850, w761313]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, w921673, w761313]
    simp [w633258]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at w674354
  refine ⟨by rw [w472901, h₀, h₁, w674354, w553500]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, w674354, div_one, w553500]
  exact w034740 y hy

end w387988.w206840
