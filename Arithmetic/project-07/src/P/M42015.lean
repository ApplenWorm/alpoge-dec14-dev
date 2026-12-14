module
public import P.M35595
import P.M99787
import P.M89227
import P.M30915

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
open w387988.w897473.w624198

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem w254049 {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : w887255 P t y) (w022361 : P.Monic) (w676923 : w027929 P g)
    (w550723 : v319926 P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ v208099 F t y g H (f i))
    (w477261 : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ w146028 F t d ∧
        v208099 F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ w146028 F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set w112108 := g * g + (g + 1) ^ 2 with hDN
  set w219439 := g * (d + w112108 + 1) + g with w285842
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with w819175
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => w552000 _) w550723
  set n := P.natDegree with hn
  have w143865 : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := w676923.1
  have w595624 : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have w722820 : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have w290384 : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have w357075 : 0 ≤ C0 := by positivity
  choose A B hB0 w526915 w327331 w799023 w380295 hAB using fun i => (hf i).2
  choose Q R w165837 w201026 w914978 w830040 using fun i => w319761 w022361 w676923 w550723 (w526915 i) (w799023 i) hH hH
  set w708367 : F[X] := ∏ i, B i with hBc
  have w807650 : w708367 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨w370920, w860874⟩ := w643720 Finset.univ B hH w327331 w380295
  have w931330 : w708367.natDegree ≤ g * g := w370920.trans (Nat.mul_le_mul_right _ hι)
  have w455694 : ∀ m, ht (w708367.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (w860874 m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans w290384) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [w819175]; ring
  set w017481 : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with w020163
  have hsplit : ∀ i, w708367 = B i * w017481 i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set w294869 : ι → Fin n → F[X] := fun i j => w017481 i * (R i).coeff j with w644293
  have hBf : ∀ i, aeval t w708367 * f i = ∑ j : Fin n, aeval t (w294869 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [w165837 i, eval₂_add, eval₂_mul, w595624, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum w143865 (w201026 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w644293, map_mul]
    ring
  have w936500 : ∀ i j, (w294869 i j).natDegree ≤ w112108 := by
    intro i j
    obtain ⟨hd, -⟩ := w643720 (Finset.univ.erase i) B hH w327331 w380295
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (w017481 i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (w914978 i j)
  have w043238 : ∀ i j m, ht ((w294869 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := w643720 (Finset.univ.erase i) B hH w327331 w380295
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have w533593 : ∀ k, ht ((w017481 i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans w290384) (by linarith)
        _ = _ := by ring
    have h1 := w979866 (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) w533593
      (fun k => w830040 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [w819175]; ring
  set w811387 := d + w112108 with w838079
  let E : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let w737117 : (((Fin n × Fin (w811387 + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (w811387 + 1),
      if p.1 = j then C (v (Sum.inl p)) * (w708367 * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * w294869 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (w708367 * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (w294869 i j).coeff m)
  have hcoeff : ∀ v j m, (w737117 v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [w737117, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have w079947 : ∀ i, aeval t w708367 * f i = ∑ j : Fin n, aeval t (w294869 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F, aeval t w708367 * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (w737117 v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (w811387 + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (w708367 * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (w811387 + 1), aeval t w708367 * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * w294869 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t w708367 * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, w079947 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w737117, map_add, add_mul, map_sum, Finset.sum_mul]
  set w989147 := w811387 + g * g + w112108 + 1 with w057181
  have w923883 : ∀ v j, (w737117 v j).natDegree ≤ w811387 + g * g + w112108 := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((w936500 i j).trans ?_)
      linarith
  have w023342 : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact w455694 _
        · rw [w158926]; positivity
      · rw [w158926]; positivity
    | inr i => exact w043238 i j m
  have w441061 : ∀ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin w989147 //
        d + w708367.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + w708367.natDegree < m + e * (j : ℕ) → (w737117 v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < w989147
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w923883 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, w901049, w197527⟩ := w200632
    (fun (r : {r : Fin n × Fin w989147 // d + w708367.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => w023342 _ _ _)
  have w214345 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have w110784 := w447206 hM w022361
  have w609943 : ∀ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (w214345.pow _).mul (w110784.pow _)
    | inr i => exact (hf i).1
  have w759487 : ∀ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F, aeval t w708367 * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then w737117 v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then w737117 v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + w708367.natDegree < m + e * (j : ℕ) → (w737117 v j).coeff m = 0) →
      ∑ c, v c • E c ∈ w146028 F t d := by
    intro v w573381
    refine ⟨w609943 v, (w041986 hM e d hw hinf w708367 w807650 _ _ (w609943 v) (w759487 v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact w573381 ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (w811387 + 1)) ⊕ ι) ≤ w219439 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [w285842]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have w091998 : ∀ k j m, ht ((w737117 (w k) j).coeff m) ≤
      (w219439 : ℝ) * (C0 + w219439.factorial * (w219439 * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (w566873 _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (w811387 + 1)) ⊕ ι)
    have w220495 : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (w748277 _ _).trans (add_le_add (w023342 j m c) (w197527 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (w811387 + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (w811387 + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => w220495 c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := w397517 hcard w357075 hH
  have w775035 : 1 ≤ w219439 := by rw [w285842]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (w441061 (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have w539986 : ∀ i, (∑ j : Fin n, C (w737117 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (w737117 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = w737117 (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have w619423 : C0 * (1 + H) ≤ (w219439 : ℝ) * (C0 + w219439.factorial * (w219439 * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ w219439 := by exact_mod_cast w775035
      have h2 : C0 ≤ (w219439 : ℝ) * (C0 + w219439.factorial * (w219439 * C0 + 1) + 1) := by
        have : C0 ≤ C0 + w219439.factorial * (w219439 * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ w219439.factorial * (w219439 * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (w737117 (w k) j) * (X : F[X][X]) ^ (j : ℕ), w708367, w807650, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (w455694 m).trans w619423, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases w539986 i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (w923883 _ _).trans ?_; linarith
    · linarith
    · rcases w539986 i with h | ⟨j, h⟩
      · rw [h, coeff_zero, w158926]; positivity
      · rw [h]; exact w091998 k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨w160042, c, hx0⟩ := w477261 x hx.1
    set w669257 := w160042 %ₘ P with w221876
    have w157218 : ∀ j, n ≤ j → w669257.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc w669257.degree < P.degree := degree_modByMonic_lt _ w022361
        _ = n := degree_eq_natDegree w022361.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have w671926 : w160042.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        w669257.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div w160042 P]
      rw [eval₂_add, eval₂_mul, w595624, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => w708367 * w669257.coeff j + ∑ i, C (c i) * w294869 i j
    have w412772 : aeval t w708367 * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t w708367 * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * w294869 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, w079947 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, w671926, eval₂_eq_sum w143865 w157218, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have w755455 : aeval t w708367 * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [w412772, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have w500537 := (w041986 hM e d hw hinf w708367 w807650 _ x hx.1 w755455).mp hx.2
    have w259020 : ∀ j : Fin n, ∀ m, d + w708367.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := w500537 j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have w600668 : ∀ j : Fin n, (w669257.coeff j).natDegree < w811387 + 1 := by
      intro j
      have w943198 : (M' j).natDegree ≤ d + w708367.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => w259020 j m (by
          have : d + w708367.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * w294869 i j).natDegree ≤ w112108 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (w936500 i j)
      by_cases h0 : w669257.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : w708367 * w669257.coeff j = M' j - ∑ i, C (c i) * w294869 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (w708367 * w669257.coeff j).natDegree = w708367.natDegree + (w669257.coeff j).natDegree :=
        natDegree_mul w807650 h0
      have h2 : (w708367 * w669257.coeff j).natDegree ≤ d + w708367.natDegree + w112108 := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact w943198.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, w838079]
    obtain ⟨v, w826706⟩ : ∃ v : ((Fin n × Fin (w811387 + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (w669257.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < w811387 + 1 →
        ∑ k : Fin (w811387 + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (w811387 + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have w975856 : ∀ j, w737117 v j = M' j := by
      intro j
      simp only [w737117, M', w826706, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (w669257.coeff j) (w600668 j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have w317883 := (w441061 v).mpr fun j m hm => by rw [w975856]; exact w259020 j m hm
    have w858801 := w901049 v w317883
    have w103759 : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, w671926, eval₂_eq_sum w143865 w157218]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (w600668 j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (w669257.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [w826706, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w826706, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (w811387 + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L w858801
    rw [← w103759]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem w434036 : w692434 := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM w022361 w676923 w550723 _ hι hw hinf hf w477261 d
  obtain ⟨s, hs, w387345, w217862⟩ := w254049 hM w022361 w676923 w550723 hι hw hinf hf w477261 d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => w552000 _) w550723
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le w676923.1
  obtain ⟨h1, h2, h3⟩ := w509420 hGG'.1 (d := d) hg
  have w816346 : G^[6] (g + d) ≤ G' (g + d) :=
    (v312080 hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans w816346), fun b hb => ⟨(w387345 b hb).1, w645148 (w387345 b hb).2
    (h2.trans w816346) ?_⟩, w217862⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have w977972 := h3.trans w816346
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast w977972
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end w387988.w897473
