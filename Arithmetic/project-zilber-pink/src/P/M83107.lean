import P.M66668
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix
theorem w208369 : w017897 := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with w836095
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [w836095]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have w966046 : 0 ≤ X := by linarith
  have w755849 : (n : ℤ) ≤ X := by rw [w836095]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [w836095]; nlinarith
  have w430777 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [w836095, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have w327966 : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ w966046 w430777 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have w371892 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := w371892.to_subtype
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' ℚ (fun r : R => w684624 (r : w295602 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → w295602 n ℤ := fun k => ((a k : R) : w295602 n ℤ) with w227885
  have w336927 : ∀ k, rr k ∈ R := fun k => (a k).2
  have w382661 : LinearIndependent ℚ (fun k => w684624 (rr k)) := hli
  have w826264 : Fintype.card κ ≤ n := by
    have := w382661.fintype_card_le_finrank
    simpa using this
  have w787425 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast w826264 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans w755849
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have w579870 : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← w079968 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply w606536 rr w382661 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with w022361
  set v : Fin n → w295602 n ℤ := fun j i => Pm i j with w573381
  have w261986 : A * Pm = 0 := w695239 A
  have w908846 : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun w261986 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, w573381] using this
  have w666257 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : w684624 r ∈ Submodule.span ℚ (Set.range (fun k => w684624 (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => w684624 (r : w295602 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← w477261] at h
      exact h
    rw [dotProduct_comm]
    exact w326226 rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact w908846 k j)
  have w914168 : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (w336927 k) i).trans (by exact_mod_cast hBX)
  have w046257 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => w914168 k i
  have w954584 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := w804558 A Aᵀ X X w914168 w046257 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have w555566 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have w462571 : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          w040122 H _ w555566 w954584 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact w760674 w826264 w755849 hX1
      _ ≤ X ^ (n + 3 * n) := w462571 n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := w710972 H _ w954584
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact w760674 w826264 w755849 hX1
      _ ≤ X ^ (n + 3 * n) := w462571 n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          w804558 _ _ _ _ w046257 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          w804558 _ _ _ _ hM1 w914168 i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [w022361, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg w966046 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => w666257 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (w327966 (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (w336927 k)
      simpa [Matrix.mulVec, dotProduct, hA, w885022, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := w849325 A x hAx
    have hsum : ∑ j, x j • w283547 (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, w885022, w573381, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast w579870
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • w283547 (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K w594884 hK hnd
    obtain ⟨N, w595136, w285842, w984532⟩ := w851642 R v w666257 K hK hnd (X ^ (4 * n + 5)) X (by positivity) w966046
      hvb (fun i j => (w594884 i j).trans hBX)
    refine ⟨N, w595136, ?_, w984532⟩
    have hfin := w019865 n X hX2 w755849
    have := (w285842.trans hfin).trans (w327966 (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this
end w581521.w926680
