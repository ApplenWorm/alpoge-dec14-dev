import P.M91589

noncomputable section

open Set w439130.V.w052580

namespace w439130.w705092.v746865

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w371487 {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (v827334 k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem w916673 (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def w242558 {d n : ℕ} {y : Fin d → K} (A : v420879 k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.w907786 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.w907786 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem w826552 {d n : ℕ} {y : Fin d → K} (A : v420879 k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, w242558 A t i ∈ R) : A.w077896 R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem w388928 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (w365541 : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have w597482 : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left w365541 _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ w597482] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem w670007 (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w681963 : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he w681963, mul_nonneg (mul_nonneg he w681963) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem w719372 : w059921 := by
  intro w188932 w759689 w729143 w886819 w760459 w093715 w676242 w250473 w175841 w819823 w914480 hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((w188932 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := w916673 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [w927390, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have w592256 : w502629 k K (n + 1) := ⟨_, hb⟩
    have w121828 : Nonempty (v827334 k K) := w371487 y
    obtain ⟨A⟩ := w759689 k K (n + 1) d y w121828 w592256 hinj hy0 hy1
    obtain ⟨w427540, w203463⟩ := ((w188932 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have w083319 : v511422 A.D (y ∘ w427540) ≠ 0 := (((w188932 k K (n + 1)).2 A.D).2.1 w592256 _).1 w203463
    obtain ⟨c, hc⟩ := w729143 k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := w093715 k K _ (n + 1) A.v932159 A.D (w242558 A (v511422 A.D (y ∘ w427540))⁻¹) w121828 A.basis A.dual
    obtain ⟨w318535, ht⟩ := w826552 A _ R hu
    have w651147 := w175841 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU
    obtain ⟨N, w128421, T, hcov, hdisc⟩ := w250473 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU
    have w942388 := w914480 (n + 1) d N c (w703009 R) U (w703009.v821038 y) (A.v668546 U c) T _ _ hU.w023062 w651147.1
      (w651147.2 N w128421 T hcov hdisc)
    have hindep := (w676242 k K (n + 1) R U A.v932159 (y ∘ w427540) A.D hU (fun i => (w318535.2.1 _).1) w083319 ht).1
    obtain ⟨s, e', hs, hdom⟩ := w886819 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have w190203 : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have w221290 : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have w362547 := hPos n d (w703009 R) U (w703009.v821038 y) (A.v668546 U c) w427540 hU.w023062 hU.w823947.isOpen w651147.1 hindep
      w942388 ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, w365541⟩ := w819823 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU _ w190203 w362547
    obtain ⟨cc, hcc, hlv⟩ := ((w188932 k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he w190203, w670007 ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨w277002, w055743⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := w760459 k K (n + 1) d y (A.ring w277002 : Set K) (A.z w277002) (A.a w277002) A.D O hy0 (A.w667821 w277002).2
      (fun x hx => w055743 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨w908569, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := w365541 O w277002 w055743 w908569
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y w908569) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact w388928 hY w221290 (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end w439130.w705092.v746865
