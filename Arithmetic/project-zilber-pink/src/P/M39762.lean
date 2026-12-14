import Mathlib
import P.M35830
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)

open Metric

def w834697 {m : ℕ} (Q : w427199 m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def w386392 {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def w634767 {m : ℕ} (P : w427199 m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def w480013 {m : ℕ} (P : w427199 m ℤ) : w427199 m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem w266103 {m : ℕ} (P : w427199 m ℤ) (a : Fin m → ℤ) :
    w386392 (P *ᵥ a) = w480013 P *ᵥ w386392 a := by
  ext k
  simp [w386392, w480013, Matrix.mulVec, dotProduct]

theorem w909004 {m : ℕ} (Q A : w427199 m ℝ) (v : Fin m → ℝ) :
    w834697 (Aᵀ * Q * A) v = w834697 Q (A *ᵥ v) := by
  simp only [w834697, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem w744983 {m : ℕ} (A B : w427199 m ℤ) (j : Fin m) : w634767 (A * B) j = A *ᵥ w634767 B j := by
  ext k
  simp [w634767, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem w010143 {m : ℕ} (P : w473129 m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem w131715 {m : ℕ} (P : w427199 m ℤ) : (w480013 P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [w480013] using h.symm

theorem w141425 {m : ℕ} (P : w473129 m) : (w480013 P.1).det ^ 2 = 1 := by
  rw [w131715]
  rcases Int.isUnit_iff.mp (w010143 P) with h1 | h1 <;> simp [h1]

theorem w301291 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem w217769 {m : ℕ} (Q : w427199 m ℝ) : w834697 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [w834697, dotProduct, Matrix.mulVec]

theorem w273233 {m : ℕ} (Q : w427199 m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ w834697 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, w834697]
  · have hcont : Continuous (w834697 Q) := by
      rw [w217769]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, w159613⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < w834697 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [w834697] using this
    refine ⟨w834697 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | w573381
    · simp [w834697]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr w573381
      set w := ‖v‖⁻¹ • v with w032782
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : w834697 Q u ≤ w834697 Q w := w159613 hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : w834697 Q v = ‖v‖ ^ 2 * w834697 Q w := by
        conv_lhs => rw [hvw]
        simp only [w834697, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem w231752 {m : ℕ} (Q : w427199 m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | w834697 Q (w386392 a) ≤ R}.Finite := by
  obtain ⟨c, hc, w734129⟩ := w273233 Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : w834697 Q (w386392 a) ≤ R := ha
  have hn : ‖w386392 a‖ ≤ N := by
    have h1 : c * ‖w386392 a‖ ^ 2 ≤ |R| := (w734129 _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖w386392 a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖w386392 a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (w386392 a) k).trans hn
    simpa [w386392, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem w898860 {m : ℕ} (Q : w427199 (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : w473129 (m + 1), ∀ P : w473129 (m + 1), ∀ i,
    w834697 Q (w386392 (w634767 P₀.1 0)) ≤ w834697 Q (w386392 (w634767 P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => w834697 Q (w386392 a)
  let R := f (w634767 (1 : w473129 (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : w473129 (m + 1), ∃ i, w634767 P.1 i = a}
  have hT : T.Finite := (w231752 Q hQ R).subset Set.inter_subset_left
  have w713276 : T.Nonempty := ⟨w634767 (1 : w473129 (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨w350021, P₁, i₁, hP₁⟩, w159613⟩ := Set.exists_min_image T f hT w713276
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (w010143 P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : w634767 (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [w634767, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (w634767 P.1 i) ≤ R
  · exact w159613 _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact w350021.trans h.le

theorem w232137 : ∀ m : ℕ, ∀ Q : w427199 m ℝ, Q.PosDef →
    ∃ P : w473129 m, ∏ i, w834697 Q (w386392 (w634767 P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := w898860 Q hQ
    set A := w480013 P₀.1 with hA
    have w020695 : IsUnit A.det := by
      rw [hA, w131715]
      rcases Int.isUnit_iff.mp (w010143 P₀) with h1 | h1 <;> simp [h1]
    have w376120 : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr w020695)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have w960399 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same w376120
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := w960399.isHermitian.apply i j
      simpa using this.symm
    have w051756 : ∀ v, v ≠ 0 → 0 < w834697 Q₁ v := fun v w573381 => by
      have := w960399.dotProduct_mulVec_pos w573381
      simpa [w834697] using this
    have w883578 : ∀ v, 0 ≤ w834697 Q₁ v := fun v => by
      have := w960399.posSemidef.dotProduct_mulVec_nonneg v
      simpa [w834697] using this
    set l := Q₁ 0 0 with hl
    have w452148 : l = w834697 Q (w386392 (w634767 P₀.1 0)) := by
      have e0 : w386392 (w634767 P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [w386392, w634767, A, w480013]
      rw [e0, ← w909004]
      simp [w834697, Q₁, l]
    have w377836 : 0 < l := w960399.diag_pos
    set Q' : w427199 m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have w759487 : ∀ (t : ℝ) (w : Fin m → ℝ), w834697 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + w834697 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have w660186 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [w660186, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [w834697, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have w880034 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have w894987 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos w880034 fun w hw => ?_
      have w713276 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := w051756 _ w713276
      rw [w759487] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [w834697] using h1
    have w915752 : ∀ v, 0 ≤ w834697 Q' v := fun v => by
      have := w894987.posSemidef.dotProduct_mulVec_nonneg v
      simpa [w834697] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have w557112 : Q.det = l * Q'.det := by
      have w201479 : Q₁.det = Q.det := by
        have hsq := w141425 P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : w427199 (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, w301291 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have w089491 : (E * Q₁).det = l * Q'.det := by
        rw [w301291]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← w201479, ← w089491, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' w894987
    set r : Fin m → ℤ := fun j => round (-(β (w386392 (w634767 P'.1 j)))) with hr
    let B : w427199 (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have w259668 : IsUnit B.det := by
      rw [w301291 B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using w010143 P'
    let w496364 : w473129 (m + 1) := Matrix.nonsingInvUnit B w259668
    refine ⟨P₀ * w496364, ?_⟩
    have hcol : ∀ j, w834697 Q (w386392 (w634767 (P₀ * w496364).1 j)) = w834697 Q₁ (w386392 (w634767 B j)) := by
      intro j
      show w834697 Q (w386392 (w634767 (P₀.1 * B) j)) = _
      rw [w744983, w266103, hQ₁, w909004]
    have w800715 : ∀ j, l ≤ w834697 Q₁ (w386392 (w634767 B j)) := fun j => by
      rw [← hcol, w452148]
      exact hP₀ _ j
    have hc0 : w834697 Q₁ (w386392 (w634767 B 0)) = l := by
      have e : w386392 (w634767 B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, w386392, w634767]
      rw [e, w759487]
      simp [hβ, w834697]
    have hcs : ∀ j, w834697 Q₁ (w386392 (w634767 B j.succ)) =
        l * ((r j : ℝ) + β (w386392 (w634767 P'.1 j))) ^ 2 + w834697 Q' (w386392 (w634767 P'.1 j)) := by
      intro j
      have e : w386392 (w634767 B j.succ) = Fin.cons (r j : ℝ) (w386392 (w634767 P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, w386392, w634767]
      rw [e, w759487]
    have hb : ∀ j, w834697 Q₁ (w386392 (w634767 B j.succ)) ≤ 2 * w834697 Q' (w386392 (w634767 P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (w386392 (w634767 P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (w386392 (w634767 P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have w122819 : ((r j : ℝ) + β (w386392 (w634767 P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := w800715 j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left w122819 w377836.le
      have h4 := w915752 (w386392 (w634767 P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have w462571 : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have w074390 := w894987.det_pos
    calc l * ∏ j : Fin m, w834697 Q₁ (w386392 (w634767 B j.succ))
        ≤ l * ∏ j : Fin m, (2 * w834697 Q' (w386392 (w634767 P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ w377836.le
          exact Finset.prod_le_prod₀ (fun j _ => w883578 _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, w834697 Q' (w386392 (w634767 P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [w557112]

theorem w562213 (D : w063846) (hS : v699051 D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem w144514 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : (D.w569409 y).PosDef := by
  have h1 : y ∈ w715738 D.L := connectedComponentIn_subset (w715738 D.L) D.y₀ hy
  simp only [w715738, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem w942873 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    (D.w569409 y).det = |(((w825663 D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (w144514 D hy).det_pos
  have h1 : y ∈ w715738 D.L := connectedComponentIn_subset (w715738 D.L) D.y₀ hy
  simp only [w715738, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have w848249 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [w848249, add_neg_cancel, smul_zero, add_zero]
  have w958299 : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have w557674 : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [w958299] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : w825663 D.L ℝ = w480013 (w825663 D.L ℤ) := by
    ext i j
    simp [w825663, w480013]
  rw [← abs_of_pos hpos]
  show |(-(w825663 D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, w557674,
    mul_one, hK, w131715]

theorem w448958 {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem w456475 {m : ℕ} (a : Fin m → ℤ) : w729349 (w684624 a) = w386392 a := by
  ext k
  simp [w729349, w684624, w386392]

theorem w525949 (N : ℕ) (D : w063846) (X : ℕ) (hn : D.n ≤ N) (hS : v699051 D) (hX : |(w825663 D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : w295602 D.n ℝ) (hT : w739545 D Z y) :
      ∃ P : w473129 D.n, ∀ i, w770535 D y (w729349 (w684624 (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, w125360⟩ := hT
  have hQ := w144514 D hy
  obtain ⟨P, hP⟩ := w232137 D.n (D.w569409 y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := w562213 D hS
  have e : ∀ i, w770535 D y (w729349 (w684624 (P.1ᵀ i))) = w834697 (D.w569409 y) (w386392 (w634767 P.1 i)) := by
    intro i
    rw [w456475]
    rfl
  have w266023 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * w834697 (D.w569409 y) (w386392 a) := by
    intro a ha
    have := w125360 a ha
    rw [w456475] at this
    exact this
  have w512847 : (1 : ℝ) ≤ Z := by
    have w713276 : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := w266023 _ w713276
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have w247349 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, w634767 P.1 i ≠ 0 := by
    intro i h
    have hc : w634767 P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [w634767, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have w800715 : ∀ i, 1 / (Z : ℝ) ≤ w834697 (D.w569409 y) (w386392 (w634767 P.1 i)) := by
    intro i
    rw [div_le_iff₀ w247349]
    have := w266023 _ (hcol i)
    linarith
  have w557112 : (D.w569409 y).det ≤ X := by
    rw [w942873 D hy]
    have : |(((w825663 D.L ℤ).det : ℤ) : ℝ)| = ((|(w825663 D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (w448958 _ (by positivity) w800715 i).trans
    (hP.trans (mul_le_mul_of_nonneg_left w557112 (by positivity)))
  rw [e]
  set q := w834697 (D.w569409 y) (w386392 (w634767 P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have w042980 : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb w042980.le
    rwa [mul_assoc, inv_mul_cancel₀ w042980.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have w755456 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have w051239 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact w755456
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem w097032 (N : ℕ) : ∃ c : ℕ, ∀ (D : w063846) (X : ℕ), D.n ≤ N → v699051 D → |(w825663 D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : w295602 D.n ℝ), w739545 D Z y →
      ∃ P : w473129 D.n, ∀ i, w770535 D y (w729349 (w684624 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => w525949 N D X hn hS hX Z y hT⟩

def w144837 (D : w063846) (i : Fin D.n) : w427199 D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def w451497 (D : w063846) (a b : w295602 D.n ℝ) : ℝ := a ⬝ᵥ w825663 D.L ℝ *ᵥ b

theorem w807881 (D : w063846) (x : w295602 D.n ℝ) : ad D.L ℝ x = ∑ i, x i • w144837 D i := rfl

theorem w803850 (D : w063846) (i j : Fin D.n) :
    w144837 D i * w144837 D j - w144837 D j * w144837 D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • w144837 D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [w144837, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem w207484 (D : w063846) (v w : w295602 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (w144837 D i * w144837 D j) := by
    rw [w807881, w807881, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (w144837 D j * w144837 D i) := by
    rw [w807881, w807881, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have w694113 : ∑ i, ∑ j, (v i * w j) • (w144837 D i * w144837 D j - w144837 D j * w144837 D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • w144837 D k := by
    simp only [w803850, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [w694113, w807881]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, w807881, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w144837,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w890670 (D : w063846) (a b : w295602 D.n ℝ) : w451497 D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [w807881, w807881, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [w451497, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (w825663 D.L ℝ) i j = (w144837 D i * w144837 D j).trace := by
    simp only [w825663, Matrix.of_apply, w144837, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem w959638 (D : w063846) (a b : w295602 D.n ℝ) : w451497 D a b = w451497 D b a := by
  rw [w890670, w890670, Matrix.trace_mul_comm]

theorem w492329 (D : w063846) (v a b : w295602 D.n ℝ) :
    w451497 D (ad D.L ℝ v *ᵥ a) b = -w451497 D a (ad D.L ℝ v *ᵥ b) := by
  rw [w890670, w890670, w207484, w207484]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem w497759 (D : w063846) (x z : w295602 D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [w807881, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w432502 (D : w063846) (x z : w295602 D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [w807881, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem w735940 (D : w063846) (x z : w295602 D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [w807881, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, w144837, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem w359843 (D : w063846) (y u w : w295602 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [w207484, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def w503719 (D : w063846) (y : w295602 D.n ℝ) : w427199 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem w401057 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ w715738 D.L := connectedComponentIn_subset (w715738 D.L) D.y₀ hy
  simp only [w715738, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem w059959 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : w503719 D y * w503719 D y = 1 := by
  have h3 := w401057 D hy
  set A := ad D.L ℝ y
  have w848249 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc w503719 D y * w503719 D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [w503719, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [w848249, add_neg_cancel, smul_zero, add_zero]

theorem w194062 (D : w063846) (y : w295602 D.n ℝ) : D.w569409 y = -(w825663 D.L ℝ * w503719 D y) := rfl

theorem w002341 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v : w295602 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← w401057 D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem w538441 (D : w063846) (x : w295602 D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [w807881, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem w530536 (D : w063846) (t : ℝ) (x : w295602 D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [w807881, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem w794860 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (u w : w295602 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => w359843 D y a b
  have w915672 := w002341 D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have w694113 := d u (ad D.L ℝ y *ᵥ w)
  have w033666 := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have w574061 := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have w727708 := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have w732227 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, w694113]
    module
  have w245486 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [w732227, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, w033666, w574061, w727708]
    module
  have h := w915672 (ad D.L ℝ u *ᵥ w)
  rw [w245486, e1, w915672 u, w915672 w, w538441, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have w977972 := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using w977972

theorem w781386 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (u w : w295602 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := w794860 D hy (ad D.L ℝ y *ᵥ u) w
  rw [w002341 D hy, w538441, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem w397025 {m : ℕ} (t : ℝ) (M : w427199 m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w951604 (D : w063846) (y z : w295602 D.n ℝ) :
    w503719 D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [w503719, Matrix.add_mulVec, Matrix.one_mulVec, w397025, pow_two, ← Matrix.mulVec_mulVec]

theorem w216942 (D : w063846) (y u w : w295602 D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [w359843 D y u w, Matrix.mulVec_add, w359843 D y (ad D.L ℝ y *ᵥ u) w, w359843 D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem w182085 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (u w : w295602 D.n ℝ) :
    w503719 D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (w503719 D y *ᵥ u) *ᵥ (w503719 D y *ᵥ w) := by
  rw [w951604, w951604, w951604, w216942, w497759, w530536, Matrix.add_mulVec, w397025, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← w781386 D hy]
  module

theorem w658225 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v : w295602 D.n ℝ) :
    ad D.L ℝ (w503719 D y *ᵥ v) = w503719 D y * ad D.L ℝ v * w503719 D y := by
  have H : ∀ w, (w503719 D y * ad D.L ℝ v * w503719 D y) *ᵥ w = ad D.L ℝ (w503719 D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w182085 D hy, Matrix.mulVec_mulVec w (w503719 D y) (w503719 D y),
      w059959 D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem w183290 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a b : w295602 D.n ℝ) :
    w451497 D (w503719 D y *ᵥ a) (w503719 D y *ᵥ b) = w451497 D a b := by
  rw [w890670, w890670, w658225 D hy, w658225 D hy]
  have hθ := w059959 D hy
  set θ := w503719 D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def w637519 (D : w063846) (y a b : w295602 D.n ℝ) : ℝ := a ⬝ᵥ D.w569409 y *ᵥ b

theorem w132193 (D : w063846) (y a b : w295602 D.n ℝ) : w637519 D y a b = -w451497 D a (w503719 D y *ᵥ b) := by
  simp only [w637519, w194062, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, w451497]

theorem w096596 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a b : w295602 D.n ℝ) :
    w637519 D y a b = w637519 D y b a := by
  rw [w132193, w132193, ← w183290 D hy a, Matrix.mulVec_mulVec, w059959 D hy, Matrix.one_mulVec,
    w959638]

theorem w903284 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v a b : w295602 D.n ℝ) :
    w637519 D y (ad D.L ℝ v *ᵥ a) b = -w637519 D y a (ad D.L ℝ (w503719 D y *ᵥ v) *ᵥ b) := by
  rw [w132193, w132193, w492329, w658225 D hy]
  have e : w503719 D y *ᵥ ((w503719 D y * ad D.L ℝ v * w503719 D y) *ᵥ b) = ad D.L ℝ v *ᵥ (w503719 D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, w059959 D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem w505220 {m : ℕ} (M : w427199 m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with w819175 | w222260
  · by_cases hB : B = 0
    · rw [hB, ← w819175]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← w819175]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ w222260] at this
    linarith

theorem w801355 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w637519 D y v v := by
  have := (w144514 D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [w637519] using this

theorem w086803 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a b : w295602 D.n ℝ) :
    w451497 D a b ^ 2 ≤ w637519 D y a a * w637519 D y b b := by
  have h := w505220 (D.w569409 y) (fun a b => w096596 D hy a b) (fun v => w801355 D hy v) a (w503719 D y *ᵥ b)
  have e1 : a ⬝ᵥ D.w569409 y *ᵥ (w503719 D y *ᵥ b) = -w451497 D a b := by
    rw [← w637519, w132193, Matrix.mulVec_mulVec, w059959 D hy, Matrix.one_mulVec]
  have e2 : (w503719 D y *ᵥ b) ⬝ᵥ D.w569409 y *ᵥ (w503719 D y *ᵥ b) = w637519 D y b b := by
    rw [← w637519, w132193, w132193, Matrix.mulVec_mulVec, w059959 D hy, Matrix.one_mulVec, w959638]
  rw [e1, e2, neg_sq] at h
  simpa [w637519] using h

theorem w465407 : ∀ m : ℕ, ∀ Q : w427199 m ℝ, Q.PosDef → ∃ R : w427199 m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have w332728 : ∀ v, v ≠ 0 → 0 < w834697 Q v := fun v w573381 => by
      have := hQ.dotProduct_mulVec_pos w573381
      simpa [w834697] using this
    set l := Q 0 0 with hl
    have w377836 : 0 < l := hQ.diag_pos
    set Q' : w427199 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have w759487 : ∀ (t : ℝ) (w : Fin m → ℝ), w834697 Q (Fin.cons t w) = l * (t + β w) ^ 2 + w834697 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have w660186 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [w660186, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [w834697, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have w880034 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have w894987 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos w880034 fun w hw => ?_
      have w713276 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := w332728 _ w713276
      rw [w759487] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [w834697] using h1
    obtain ⟨S, hS⟩ := ih Q' w894987
    have w721173 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt w377836.le
    have w478145 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr w377836).ne'
    let R : w427199 (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, w721173, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt w377836.le]
      ring

theorem w050750 {m : ℕ} (N : w427199 m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem w064430 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v : w295602 D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.w569409 y = -(D.w569409 y * ad D.L ℝ (w503719 D y *ᵥ v)) := by
  ext i j
  have h := w903284 D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [w637519, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.w569409 y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.w569409 y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.w569409 y * ad D.L ℝ (w503719 D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.w569409 y *ᵥ (ad D.L ℝ (w503719 D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem w235906 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (v w : w295602 D.n ℝ) :
    w637519 D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ w637519 D y v v * w637519 D y w w := by
  have hpd := w144514 D hy
  obtain ⟨R, hR⟩ := w465407 D.n (D.w569409 y) hpd
  have w557112 : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R w557112
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R w557112
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, w637519 D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := w909004 1 R z
    simp only [Matrix.mul_one] at this
    rw [w637519, hR]
    simpa [w834697] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := w050750 N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have w592256 : (Nᵀ * N).trace = w637519 D y v v := by
    have hadj := w064430 D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.w569409 y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have w322553 : Tᵀ * D.w569409 y * T = -(D.w569409 y * ad D.L ℝ (w503719 D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have w307251 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have w694113 : (R⁻¹)ᵀ * (Tᵀ * D.w569409 y * T) * R⁻¹ = -(R * (ad D.L ℝ (w503719 D y *ᵥ v) * T) * R⁻¹) := by
      rw [w322553, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (w503719 D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (w503719 D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (w503719 D y *ᵥ v) * T) * R⁻¹) := by rw [w307251, one_mul]
    rw [e, w694113, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← w890670, w959638, w132193]
  rw [w592256] at hF
  exact hF

theorem w176299 (D : w063846) (a b c : w295602 D.n ℝ) : w451497 D a (b + c) = w451497 D a b + w451497 D a c := by
  simp [w451497, Matrix.mulVec_add, dotProduct_add]
theorem w498735 (D : w063846) (a b : w295602 D.n ℝ) (t : ℝ) : w451497 D a (t • b) = t * w451497 D a b := by
  simp [w451497, Matrix.mulVec_smul, dotProduct_smul]
theorem w947440 (D : w063846) (a b c : w295602 D.n ℝ) : w451497 D (a + b) c = w451497 D a c + w451497 D b c := by
  simp [w451497, add_dotProduct]

theorem w356530 (D : w063846) (x w : w295602 D.n ℝ) :
    w637519 D x w w = -w451497 D w w + 2 * w451497 D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [w132193, w951604, w176299, w498735, w959638 D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    w492329]
  ring

theorem w221696 (D : w063846) (y : w295602 D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := w735940 D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem w754947 (D : w063846) (y : w295602 D.n ℝ) : w503719 D y *ᵥ y = y := by
  rw [w951604, w221696, Matrix.mulVec_zero, smul_zero, add_zero]

theorem w068317 (D : w063846) (y a b c : w295602 D.n ℝ) : w637519 D y (a + b) c = w637519 D y a c + w637519 D y b c := by
  simp [w637519, add_dotProduct]
theorem w144742 (D : w063846) (y a b c : w295602 D.n ℝ) : w637519 D y a (b + c) = w637519 D y a b + w637519 D y a c := by
  simp [w637519, Matrix.mulVec_add, dotProduct_add]
theorem w511273 (D : w063846) (y a b c : w295602 D.n ℝ) : w637519 D y (a - b) c = w637519 D y a c - w637519 D y b c := by
  simp [w637519, sub_dotProduct]
theorem w128308 (D : w063846) (y a b c : w295602 D.n ℝ) : w637519 D y a (b - c) = w637519 D y a b - w637519 D y a c := by
  simp [w637519, Matrix.mulVec_sub, dotProduct_sub]

theorem w917268 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (w : w295602 D.n ℝ) :
    w637519 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ w637519 D y w w := by
  have hadj : ∀ a b, w637519 D y (ad D.L ℝ y *ᵥ a) b = -w637519 D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := w903284 D hy y a b
    rwa [w754947] at this
  have w915672 := w002341 D hy w
  have hneg : ∀ a b, w637519 D y a (-b) = -w637519 D y a b := fun a b => by simp [w637519, Matrix.mulVec_neg]
  have h1 : w637519 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -w637519 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : w637519 D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -w637519 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), w915672, hneg, neg_neg, h1]
  have h3 := w801355 D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [w068317, w144742, w144742, h2,
    w096596 D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem w845795 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a b : w295602 D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : w637519 D y a a * w637519 D y b b ≤ s ^ 2) : w451497 D a b ≤ s := by
  have h1 := (w086803 D hy a b).trans h
  nlinarith

theorem w123761 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (x w : w295602 D.n ℝ) :
    w637519 D x w w ≤ (1 + 4 * √(w637519 D y (x - y) (x - y)) + 2 * w637519 D y (x - y) (x - y)) * w637519 D y w w := by
  set d := w637519 D y (x - y) (x - y)
  set s := w637519 D y w w
  have hd : 0 ≤ d := w801355 D hy _
  have hs : 0 ≤ s := w801355 D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← w497759]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : w637519 D y a a ≤ s := w917268 D hy w
  have hb : w637519 D y b b ≤ d * s := w235906 D hy (x - y) w
  have ha0 : 0 ≤ w637519 D y a a := w801355 D hy _
  have w055743 : 0 ≤ w637519 D y b b := w801355 D hy _
  have w361782 : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : w451497 D a b ≤ s * √d := by
    apply w845795 D hy a b (by positivity)
    calc w637519 D y a a * w637519 D y b b ≤ s * (d * s) := mul_le_mul ha hb w055743 hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have w917417 : w451497 D b b ≤ d * s := by
    apply w845795 D hy b b (by positivity)
    calc w637519 D y b b * w637519 D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb w055743 (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := w356530 D y w
  have hx' := w356530 D x w
  rw [hxw, w947440, w176299, w176299, w959638 D b a] at hx'
  have : w637519 D x w w = s + 2 * (2 * w451497 D a b + w451497 D b b) := by
    rw [hx']
    have : s = -w451497 D w w + 2 * w451497 D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem w902456 (D : w063846) (v : w295602 D.n ℤ) : ad D.L ℝ (w386392 v) = w480013 (ad D.L ℤ v) := by
  ext p q
  simp only [ad, w386392, w480013, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem w144708 {m : ℕ} (A B : w427199 m ℤ) : w480013 (A * B) = w480013 A * w480013 B := by
  ext i j
  simp only [w480013, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem w005509 (D : w063846) (g : w427199 D.n ℝ) (h : ∀ i, g * w144837 D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : w295602 D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → w295602 D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [w807881, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, w807881 D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, w530536, smul_mul_assoc]

theorem w200975 (D : w063846) (γ : w473129 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : w295602 D.n ℝ) :
    w480013 γ.1 * ad D.L ℝ x = ad D.L ℝ (w480013 γ.1 *ᵥ x) * w480013 γ.1 := by
  apply w005509
  intro i
  have hi := congrArg w480013 (h (Pi.single i 1))
  have e1 : w144837 D i = ad D.L ℝ (w386392 (Pi.single i 1)) := by
    rw [w902456]
    ext p q
    simp [w144837, w480013, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : w480013 γ.1 *ᵥ Pi.single i 1 = w386392 (γ.1 *ᵥ Pi.single i 1) := by
    rw [w266103]
    congr 1
    ext k
    simp [w386392, Pi.single_apply]
  rw [e1, e2, w902456, w902456]
  rw [← w144708, ← w144708, hi]

theorem w273213 {m : ℕ} (γ : w473129 m) : w480013 γ.1 * w480013 (γ⁻¹).1 = 1 ∧ w480013 (γ⁻¹).1 * w480013 γ.1 = 1 := by
  constructor
  · rw [← w144708, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [w480013]
  · rw [← w144708, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [w480013]

theorem w177336 (D : w063846) (γ : w473129 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : w295602 D.n ℝ) :
    w451497 D (w480013 γ.1 *ᵥ a) (w480013 γ.1 *ᵥ b) = w451497 D a b := by
  obtain ⟨h1, h2⟩ := w273213 γ
  set g := w480013 γ.1
  set g' := w480013 (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [w200975 D γ h x, mul_assoc, h1, mul_one]
  rw [w890670, w890670, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem w729923 (D : w063846) (γ : w473129 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : w295602 D.n ℝ) :
    w637519 D (w480013 γ.1 *ᵥ y) (w480013 γ.1 *ᵥ v) (w480013 γ.1 *ᵥ v) = w637519 D y v v := by
  rw [w356530, w356530]
  have e : ad D.L ℝ (w480013 γ.1 *ᵥ y) *ᵥ (w480013 γ.1 *ᵥ v) = w480013 γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w200975 D γ h y]
  rw [e, w177336 D γ h, w177336 D γ h]

theorem w523948 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (γ : w473129 D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : w295602 D.n ℝ) :
    w637519 D y v v ≤ (1 + 4 * √(w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y)) +
      2 * w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y)) * w637519 D y (w480013 γ.1 *ᵥ v) (w480013 γ.1 *ᵥ v) := by
  have := w123761 D hy (w480013 γ.1 *ᵥ y) (w480013 γ.1 *ᵥ v)
  rwa [w729923 D γ h] at this

theorem w675469 (D : w063846) {M : ℕ} {γ : w473129 D.n} (hγ : γ ∈ D.w499190 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ w217210 M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem w700859 (D : w063846) (y v : w295602 D.n ℝ) (t : ℝ) : w637519 D y (t • v) (t • v) = t ^ 2 * w637519 D y v v := by
  simp [w637519, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem w599797 (D : w063846) (y v : w295602 D.n ℝ) : w637519 D y (-v) (-v) = w637519 D y v v := by
  simp [w637519, Matrix.mulVec_neg]

theorem w243570 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a b : w295602 D.n ℝ) :
    w637519 D y (a - b) (a - b) ≤ 2 * w637519 D y a a + 2 * w637519 D y b b := by
  have h := w801355 D hy (a + b)
  have e1 : w637519 D y (a + b) (a + b) = w637519 D y a a + 2 * w637519 D y a b + w637519 D y b b := by
    rw [w068317, w144742, w144742, w096596 D hy b a]; ring
  have e2 : w637519 D y (a - b) (a - b) = w637519 D y a a - 2 * w637519 D y a b + w637519 D y b b := by
    rw [w511273, w128308, w128308, w096596 D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := w801355 D hy a
  have := w801355 D hy b
  linarith

theorem w934727 (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem w914919 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : w473129 D.n} (hγ : γ ∈ D.w499190 M)
    (u : w295602 D.n ℝ) : w637519 D y (w480013 γ.1 *ᵥ u) (w480013 γ.1 *ᵥ u) ≤
      16 * (1 + w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y)) ^ 2 * w637519 D y u u := by
  set d := w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := w801355 D hy _
  have hA := (w675469 D hγ).1
  have hA' := (w675469 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := w273213 γ
  set d' := w637519 D y (w480013 (γ⁻¹).1 *ᵥ y - y) (w480013 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := w801355 D hy _
  have hinv := w523948 D hy γ hA (w480013 (γ⁻¹).1 *ᵥ y - y)
  have e : w480013 γ.1 *ᵥ (w480013 (γ⁻¹).1 *ᵥ y - y) = -(w480013 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, w599797] at hinv
  have hF := w934727 d hd
  have w184228 : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have w575868 := w523948 D hy γ⁻¹ hA' (w480013 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at w575868
  have hF' := w934727 d' hd'
  have hu := w801355 D hy u
  have w424931 : w637519 D y (w480013 γ.1 *ᵥ u) (w480013 γ.1 *ᵥ u) ≤ (3 + 4 * d') * w637519 D y u u :=
    w575868.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact w424931.trans (mul_le_mul_of_nonneg_right this hu)

theorem w492900 {m : ℕ} (A : w427199 m ℤ) : w480013 (A - 1) = w480013 A - 1 := by
  ext i j
  simp [w480013, Matrix.one_apply]

theorem w394211 (N : ℕ) (D : w063846) (X : ℕ) (hn : D.n ≤ N) (hS : v699051 D) (hX : |(w825663 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : w295602 D.n ℝ) (hT : w739545 D Z y) (γ : w473129 D.n) (hγ : γ ∈ D.w499190 M) (w713276 : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + v974390 D y (v089970 γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := w525949 N D X hn hS hX Z y hT
  have hy := hT.1
  have w266023 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * w637519 D y (w386392 a) (w386392 a) := by
    intro a ha
    have := hT.2 a ha
    rw [w456475] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := v974390 D y (v089970 γ y)
  have w223204 : d = w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := w801355 D hy _
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have w051239 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with w646646 | w931902
  · rw [w646646, Nat.cast_zero]; positivity
  have w376090 := (w675469 D hγ).2
  set G : w427199 D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ w634767 P.1 i ≠ 0 := by
    by_contra w264725
    push_neg at w264725
    apply w713276
    have w282145 : G * P.1 = 0 := by
      ext k i
      have := congrFun (w264725 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w634767] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, w282145, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := w634767 P.1 i
  set w := G *ᵥ v
  have w157548 : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (w376090 k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : w386392 w = (M : ℝ) • w386392 a := by
    ext k
    simp only [w386392, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (w157548 k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (w157548 k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := w266023 a ha0
  have hwv : w386392 w = w480013 γ.1 *ᵥ w386392 v - w386392 v := by
    rw [w266103, w492900, Matrix.sub_mulVec, Matrix.one_mulVec]
  have w573381 : w637519 D y (w386392 v) (w386392 v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [w456475] at this
    exact this
  have w961853 := w801355 D hy (w386392 v)
  have w974735 := w914919 D hy hγ (w386392 v)
  rw [← w223204] at w974735
  have w484628 := w243570 D hy (w480013 γ.1 *ᵥ w386392 v) (w386392 v)
  rw [← hwv, hwa, w700859] at w484628
  set q := w637519 D y (w386392 a) (w386392 a)
  have w190203 : 0 ≤ q := w801355 D hy _
  have w049777 : (1 : ℝ) ≤ M := by exact_mod_cast w931902
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have w502324 : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : w637519 D y (w480013 γ.1 *ᵥ w386392 v) (w480013 γ.1 *ᵥ w386392 v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      w974735.trans (mul_le_mul_of_nonneg_left w573381 (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have w432643 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have w341115 : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := w432643.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def w242157 {m : ℕ} (d : ℤ) (A : w427199 m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem w420788 {m : ℕ} {d : ℤ} {A B : w427199 m ℤ} (hA : w242157 d A) (hB : w242157 d B) : w242157 d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem w552656 {m : ℕ} {d : ℤ} {A : w427199 m ℤ} (hA : w242157 d A) : w242157 d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem w627490 {m : ℕ} {d e : ℤ} {A B : w427199 m ℤ} (hA : w242157 d A) (hB : w242157 e B) : w242157 (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem w183169 {m : ℕ} {d e : ℤ} {A : w427199 m ℤ} (h : d ∣ e) (hA : w242157 e A) : w242157 d A :=
  fun i j => h.trans (hA i j)
theorem w870580 {m : ℕ} {d : ℤ} {A : w427199 m ℤ} (c : ℤ) (hA : w242157 d A) : w242157 d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem w011434 {m : ℕ} {d : ℤ} {X : w427199 m ℤ} (hX : w242157 d X) (q : ℕ) :
    w242157 (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine w420788 ?_ (w870580 _ (by rw [sq]; exact w627490 hX hX))
    have h1 : w242157 (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using w627490 h1 ih

theorem w443538 {m : ℕ} {X : w427199 m ℤ} (h : ∀ t : ℕ, w242157 (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem w103052 {m : ℕ} {X : w427199 m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : w242157 (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : w242157 (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have w482674 : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have w628253 : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with w734129 | rfl
  · have hR := w011434 hX q i j
    rw [hq] at hR
    have e : ((1 : w427199 m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left w628253).mp hR
    have h3 : (3 : ℤ) ∣ q * h := w482674.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have w911673 := Nat.Coprime.coprime_dvd_left h5 w734129
      norm_num at w911673
    · exact h4
  · have w694113 : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [w694113] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have w477127 : w242157 (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact w627490 hX hX
    have w110546 : w242157 (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (w477127 a b))
    have w469865 : w242157 (3 ^ (t + 2)) (X * X * X) := by
      have := w627490 w477127 hX
      refine w183169 ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (w552656 (w420788 w110546 w469865)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero w628253 (by norm_num))).mp hsum

theorem w932709 {m : ℕ} {X : w427199 m ℤ} (hX : w242157 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply w443538
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact w103052 h ih q hq hq3

theorem w324310 {m : ℕ} {X : w427199 m ℤ} (hX : w242157 3 X) (k : ℕ) : w242157 3 ((1 + X) ^ k - 1) := by
  have h := w011434 hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact w420788 (w183169 (dvd_pow_self 3 (by norm_num)) h) (w870580 _ hX)

theorem w385590 {m : ℕ} (g : w427199 m ℤ) (hg : w242157 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, w242157 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact w324310 hg j
  have hX' : ∀ j, w242157 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, w370123⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst w370123
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := w932709 (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := w932709 (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem w366099 {m : ℕ} (Q : w427199 (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have w332728 : ∀ v, v ≠ 0 → 0 < w834697 Q v := fun v w573381 => by
      have := hQ.dotProduct_mulVec_pos w573381
      simpa [w834697] using this
    set l := Q 0 0 with hl
    have w377836 : 0 < l := hQ.diag_pos
    set Q' : w427199 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have w759487 : ∀ (t : ℝ) (w : Fin m → ℝ), w834697 Q (Fin.cons t w) = l * (t + β w) ^ 2 + w834697 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have w660186 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [w660186, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [w834697, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have w880034 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have w894987 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos w880034 fun w hw => ?_
      have w713276 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := w332728 _ w713276
      rw [w759487] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [w834697] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨w894987, ?_⟩
    have w557112 : Q.det = l * Q'.det := by
        let E : w427199 (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, w301291 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have w089491 : (E * Q).det = l * Q'.det := by
          rw [w301291]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← w089491, Matrix.det_mul E Q, hE, one_mul]
    exact w557112

theorem w717368 : ∀ m : ℕ, ∀ G : w427199 m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, w557112⟩ := w366099 G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [w557112, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem w440067 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (w460799 : 1 ≤ (D.w569409 y).det) (P : w473129 D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, w637519 D y (w386392 (w634767 P.1 j)) (w386392 (w634767 P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (w573381 : w637519 D y (w386392 v) (w386392 v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with w119769
  have hU : U.det = P.1.det * a i := by
    rw [w119769, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : w427199 D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (w010143 P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set w733712 := w480013 U
      have hdU : w733712.det = (U.det : ℝ) := w131715 U
      have hinj : Function.Injective w733712.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det w733712).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (w144514 D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := w717368 D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (w733712ᵀ * D.w569409 y * w733712) j j ≤ R + T := by
        intro j
        have e : (w733712ᵀ * D.w569409 y * w733712) j j = w637519 D y (w733712 *ᵥ Pi.single j 1) (w733712 *ᵥ Pi.single j 1) := by
          rw [w637519, ← w834697, ← w909004]
          simp [w834697, Matrix.mulVec_single_one]
        have e2 : w733712 *ᵥ Pi.single j 1 = if j = i then w386392 v else w386392 (w634767 P.1 j) := by
          ext k
          simp only [w733712, Matrix.mulVec_single_one, Matrix.col_apply, w480013, Matrix.map_apply, w119769,
            Matrix.updateCol_apply]
          split_ifs <;> simp [w386392, w634767]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have w728137 : ∏ j, (w733712ᵀ * D.w569409 y * w733712) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (w733712ᵀ * D.w569409 y * w733712) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem w733768 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : w473129 D.n} (hγ : γ ∈ D.w499190 M)
    {δ : ℝ} (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y) ≤ δ) (u : w295602 D.n ℝ) :
    w637519 D y (w480013 γ.1 *ᵥ u) (w480013 γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * w637519 D y u u := by
  set d := w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y)
  have w579870 : 0 ≤ d := w801355 D hy _
  have hA := (w675469 D hγ).1
  have hA' := (w675469 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := w273213 γ
  set d' := w637519 D y (w480013 (γ⁻¹).1 *ᵥ y - y) (w480013 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := w801355 D hy _
  have hinv := w523948 D hy γ hA (w480013 (γ⁻¹).1 *ᵥ y - y)
  have e : w480013 γ.1 *ᵥ (w480013 (γ⁻¹).1 *ᵥ y - y) = -(w480013 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, w599797] at hinv
  have hF := w934727 d w579870
  have w184228 : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have w575868 := w523948 D hy γ⁻¹ hA' (w480013 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at w575868
  have hu := w801355 D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have w006139 : δ ≤ √δ := by
    have h := Real.sq_sqrt w522544
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact w575868.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem w863187 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : w473129 D.n} (hγ : γ ∈ D.w499190 M)
    {δ : ℝ} (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : w637519 D y (w480013 γ.1 *ᵥ y - y) (w480013 γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    w637519 D y (w386392 ((γ ^ j).1 *ᵥ v)) (w386392 ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * w637519 D y (w386392 v) (w386392 v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : w386392 ((γ ^ (j + 1)).1 *ᵥ v) = w480013 γ.1 *ᵥ w386392 ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, w266103]
    rw [e]
    have h := w733768 D hy hγ w522544 hδ1 hd (w386392 ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * w637519 D y (w386392 ((γ ^ j).1 *ᵥ v)) (w386392 ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * w637519 D y (w386392 v) (w386392 v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * w637519 D y (w386392 v) (w386392 v) := by ring

theorem w549092 (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem w032572 (D : w063846) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (w460799 : 1 ≤ (D.w569409 y).det) (P : w473129 D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, w637519 D y (w386392 (w634767 P.1 j)) (w386392 (w634767 P.1 j)) ≤ T)
    (γ : w473129 D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (w513829 : J = (2 * K + 1) ^ D.n)
    (w168412 : ∀ j ≤ J, ∀ i, w637519 D y (w386392 ((γ ^ j).1 *ᵥ w634767 P.1 i))
      (w386392 ((γ ^ j).1 *ᵥ w634767 P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ w634767 P.1 i = w634767 P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ w634767 P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := w440067 D hy w460799 P hT (by linarith) (hP) _ (w168412 j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← w513829]; omega
  obtain ⟨w630743, hj1, w367541, hj2, w713276, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have w027417 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ w634767 P.1 i = (γ ^ b).1 *ᵥ w634767 P.1 i →
      (γ ^ (b - a)).1 *ᵥ w634767 P.1 i = w634767 P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : w630743 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : w367541 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := w027417 _ _ heq
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact ⟨w367541 - w630743, by omega, by omega, hfix w630743 w367541 h heq'⟩
  · exact ⟨w630743 - w367541, by omega, by omega, hfix w367541 w630743 h heq'.symm⟩

theorem w080945 (N : ℕ) (D : w063846) (X : ℕ) (hn : D.n ≤ N) (hS : v699051 D) (hX : |(w825663 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : w295602 D.n ℝ) (hT : w739545 D Z y) (γ : w473129 D.n) (hγ : γ ∈ D.w499190 M) (w713276 : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * v974390 D y (v089970 γ y) := by
  obtain ⟨P, hP0⟩ := w525949 N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with w954161
  have hP : ∀ j, w637519 D y (w386392 (w634767 P.1 j)) (w386392 (w634767 P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [w456475] at this
    exact this
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have w404670 : 0 ≤ T := by positivity
  have w857782 : 1 ≤ T := one_le_pow₀ h1b
  have w460799 : 1 ≤ (D.w569409 y).det := by
    rw [w942873 D hy]
    have hpos := (w144514 D hy).det_pos
    rw [w942873 D hy] at hpos
    have w183632 : (w825663 D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs w183632
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(w825663 D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have w671926 : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have w867503 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have w144431 : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, w954161]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) w144431 _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one w671926
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have w376869 : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have w754179 : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := v974390 D y (v089970 γ y)
  have w579870 : 0 ≤ d := w801355 D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have w522544 : 0 ≤ δ := by positivity
  have w281186 : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one w281186]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have w256083 : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc w579870
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have w168412 : ∀ j ≤ J, ∀ i, w637519 D y (w386392 ((γ ^ j).1 *ᵥ w634767 P.1 i))
      (w386392 ((γ ^ j).1 *ᵥ w634767 P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := w863187 D hy hγ w522544 hδ1 w256083 (w634767 P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have w977972 := w549092 (26 * √δ) (by positivity) j hε
    have w802658 := w801355 D hy (w386392 (w634767 P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * w637519 D y (w386392 (w634767 P.1 i)) (w386392 (w634767 P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul w977972 (hP i) w802658 (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ w634767 P.1 i = w634767 P.1 i :=
    fun i => w032572 D hy w460799 P w404670 hP γ K J hK rfl w168412 i
  have w363081 : ∀ i, (γ ^ J.factorial).1 *ᵥ w634767 P.1 i = w634767 P.1 i := by
    intro i
    obtain ⟨k, w578897, w492424, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial w578897 w492424
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (w363081 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w634767] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have w376090 := (w675469 D hγ).2
  have w672845 : w242157 3 (γ.1 - 1) := by
    intro i j
    have := w376090 i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := w385590 γ.1 w672845 J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact w713276 (Units.ext (by rw [hg, Units.val_one]))

theorem w167826 : w264673 := by
  unfold w264673 w139441
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := w525949 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ w713276 h3
    have w579870 : 0 ≤ v974390 D y (v089970 γ y) := w801355 D hT.1 _
    constructor
    · have h := w080945 N D X hn hS hX M Z y hT γ hγ w713276 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) w579870)
    · have h := w394211 N D X hn hS hX M Z y hT γ hγ w713276
      refine h.trans ?_
      have w477685 : (1 : ℝ) ≤ 1 + v974390 D y (v089970 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ w477685 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end w581521.w926680
