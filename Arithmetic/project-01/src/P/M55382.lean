import P.M20782
import P.M41163

noncomputable section

open MvPolynomial IsLocalRing w341306

namespace w675311

theorem w603713 : w800738 → w741649 := by
  intro w841755 s N d
  refine ⟨(N + N * ((s + 1) * d)).factorial, Nat.factorial_pos _, ?_⟩
  intro k _ _ F Y hq hF hT hY hact
  have hm : ∀ m : ℕ, m < N + N * ((s + 1) * d) → (m : k) + 1 ≠ 0 := by
    intro m h h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos m) (Nat.succ_le_of_lt h)
    apply hq
    rw [hc, Nat.cast_mul, Nat.cast_succ, h0, zero_mul]
  obtain ⟨K, _, _, O, u, _, hO, hu⟩ := w651187.v485645 k
  obtain ⟨g, w795580, h0, hD, h1⟩ := w651187.w986759 Y hY fun m h => hm m (by omega)
  let c : k →+* Polynomial k := Polynomial.C
  let φ : Polynomial k →+* K := (Polynomial.aeval u : Polynomial k →ₐ[k] K).toRingHom
  let D : Derivation k (Polynomial k) (Polynomial k) := Polynomial.derivative'
  have hφ : map φ (map c F) = map (algebraMap k K) F := by
    rw [map_map]
    congr 2
    ext a
    simp [φ, c]
  obtain ⟨w747348, -, -, -, -, w583709, -⟩ := w841755 s N k F
  obtain ⟨-, -, -, -, -, a2, -, a3, -, w560602⟩ := w841755 s N (Polynomial k) (map c F)
  obtain ⟨-, -, -, e1, -, -, -, -, e2, -⟩ := w841755 s N K (map (algebraMap k K) F)
  have hz : ∀ h : Matrix (Fin N) (Fin N) (Polynomial k), w547636 h (0 : w572068 s N (Polynomial k)) = 0 := fun h => map_zero _
  have w579870 : w814801 D (map c F) = 0 := by
    ext1 α
    rw [(w560602 k D).1, coeff_map]
    exact Polynomial.derivative_C
  have hd : w814801 D (w547636 g.val (map c F)) = 0 := by
    rw [(w560602 k D).2.2.2 g, w579870, hz, zero_add, a3, hD, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv,
      mul_one, ← (w583709 _ c).2.1, hact, map_zero, hz]
  have hB : ∀ α, ((w547636 g.val (map c F)).coeff α).natDegree ≤ N * ((s + 1) * d) := by
    intro α
    rw [← w651187.w246800 O hO hu]
    have h2 := e2 O.toSubring (u⁻¹ ^ N • g.val.map φ) (fun β => by
      rw [coeff_map]
      exact hO _) (fun i j => (w651187.w246800 O hO hu _ _).2 (w795580 i j)) α
    rw [(e1 d ((w583709 K (algebraMap k K)).2.2.2.2 d hF)).2.1, coeff_C_mul, ← pow_mul, ← hφ, ← (a2 K φ).1, coeff_map] at h2
    exact h2
  have hP : w547636 g.val (map c F) = map c F := by
    have h3 : map (Polynomial.constantCoeff : Polynomial k →+* k) (map c F) = F := by
      ext α
      simp [coeff_map, c]
    have h2 := (a2 k Polynomial.constantCoeff).1 g.val
    rw [h0, h3, w747348] at h2
    ext1 α
    have h4 : Polynomial.derivative ((w547636 g.val (map c F)).coeff α) = 0 := by
      have h5 := ((w841755 s N (Polynomial k) (w547636 g.val (map c F))).2.2.2.2.2.2.2.2.2 k D).1 α
      rw [hd] at h5
      exact h5.symm
    have w911673 : ((w547636 g.val (map c F)).coeff α).coeff 0 = F.coeff α := by
      rw [← Polynomial.constantCoeff_apply, ← coeff_map, h2]
    rw [w651187.const (fun m h => hm m (by omega)) (hB α) h4, w911673, coeff_map]
  have hg := hT K O (Units.map (φ.mapMatrix : Matrix (Fin N) (Fin N) (Polynomial k) →+* _).toMonoidHom g) hO (by
    have h2 := (a2 K φ).1 g.val
    rw [hP, hφ] at h2
    exact h2.symm)
  ext i j
  have h2 : (g.val i j).natDegree ≤ 0 := by
    rw [← w651187.w246800 O hO hu, pow_zero, one_mul]
    exact hg i j
  rw [← h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end w675311
