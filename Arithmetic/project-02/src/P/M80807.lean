import P.M55273

noncomputable section

open Set w439130.V.w052580

namespace w439130.w705092.w374723
open v746865
open w772194 (w142498 w685947)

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

private def w242558 {d n : ℕ} {y : Fin d → K} (A : v420879 k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.w907786 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.w907786 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem w826552 {d n : ℕ} {y : Fin d → K} (A : v420879 k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, w242558 A t i ∈ R) : A.w077896 R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem v939105 (φ : w703009 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [w703009.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem v855644 (φ : w703009 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [w703009.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  simp only [w703009.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem v422543 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := v939105 φ hs hs'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

private theorem w663163 {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : w703009 R) : 1 ≤ w142498 (φ.v821038 y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.v821038 y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.v821038 y a‖ ^ 2
  simpa [w703009.v821038, hy1, v511997] using h

end Points

private theorem w935348 [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : v420879 k y (n + 1))
    {R : Subalgebra k K} (hR : v798222 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, w685947 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : w703009 R, ‖φ.val s‖ ^ 2 * (1 + w142498 (φ.v821038 A.v932159)) ≤ C * w142498 (φ.v821038 y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have w619250 : w142498 (φ.v821038 fun a => y a ^ e) ≤ (d + 2) * w142498 (φ.v821038 y) ^ e := by
    calc w142498 (φ.v821038 fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [w142498, w703009.v821038, v855644 φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), w142498 (φ.v821038 y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.v821038 y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * w142498 (φ.v821038 y) ^ e := by simp
  have hN : 0 ≤ w142498 (φ.v821038 fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + w142498 (φ.v821038 A.v932159)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [v939105 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, v511997, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * w142498 (φ.v821038 fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * w142498 (φ.v821038 fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * w142498 (φ.v821038 y) ^ e) :=
        mul_le_mul_of_nonneg_left w619250 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * w142498 (φ.v821038 y) ^ e := by ring

private theorem w508087 [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : w166840 (w703009 R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = w703009.v821038 ξ) (w245098 : U.w418478 (w703009.val s))
    (w713276 : U.Ω.Nonempty) (hs : ∀ φ : w703009 R, φ.val s ≠ 0) (hy : ∀ φ : w703009 R, 1 ≤ w142498 (φ.v821038 y))
    (hC : ∀ φ : w703009 R, ‖φ.val s‖ ^ 2 * (1 + w142498 (φ.v821038 ξ)) ≤ C * w142498 (φ.v821038 y) ^ e) :
    U.w618655 ((e : ℝ) • v034202 (w703009.v821038 y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (w703009.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (w245098.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < w142498 (w703009.v821038 y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + w142498 (U.p x) := by
      have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have w354342 : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • v034202 (w703009.v821038 y) - U.α) : w703009 R → ℝ) x) =
        w142498 (w703009.v821038 y x) ^ e / (1 + w142498 (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v034202, w166840.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [w354342, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := w713276
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

theorem w049221 : w100964 := by
  intro w188932 w759689 w729143 w886819 w760459 w093715 w676242 w250473 w175841 w819823 w970472 w914480 hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((w188932 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := w916673 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [w927390, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have w592256 : w502629 k K (n + 1) := ⟨_, hb⟩
    have w121828 : Nonempty (v827334 k K) := w371487 y
    obtain ⟨A⟩ := w759689 k K (n + 1) d y w121828 w592256 hinj hy0 hy1
    obtain ⟨w427540, w203463⟩ := ((w188932 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have w083319 : v511422 A.D (y ∘ w427540) ≠ 0 := (((w188932 k K (n + 1)).2 A.D).2.1 w592256 _).1 w203463
    obtain ⟨c, hc⟩ := w729143 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := w886819 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := w093715 k K _ (n + 1) A.v932159 A.D (w242558 A ![(v511422 A.D (y ∘ w427540))⁻¹, s, s⁻¹]) w121828
      A.basis A.dual
    obtain ⟨w318535, ht⟩ := w826552 A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (w318535.2.1 a).1
    have w651147 := w175841 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU
    obtain ⟨N, w128421, T, hcov, hdisc⟩ := w250473 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU
    have w942388 := w914480 (n + 1) d N c (w703009 R) U (w703009.v821038 y) (A.v668546 U c) T _ _ hU.w023062 w651147.1
      (w651147.2 N w128421 T hcov hdisc)
    have hindep := (w676242 k K (n + 1) R U A.v932159 (y ∘ w427540) A.D hU (fun i => hyR _) w083319 (ht 0)).1
    have hpos := hPos n d (w703009 R) U (w703009.v821038 y) (A.v668546 U c) w427540 hU.w023062 hU.w823947.isOpen w651147.1 hindep w942388
    obtain ⟨C, hC⟩ := w935348 A hU.w483221 hyR w318535.1 (ht 1) hdom
    have w619423 : U.w618655 ((e : ℝ) • v034202 (w703009.v821038 y) - U.α) :=
      w508087 U A.v932159 y hU.proj (hU.w998366 s (ht 1)) hU.w023062.2.nonempty
        (fun φ => v422543 φ (ht 1) (ht 2) hs) (w663163 hy1) hC
    obtain ⟨h, hh, w713276⟩ := w970472 (n + 1) d e (w703009 R) U (w703009.v821038 y) (A.v668546 U c) w427540 hU.w023062 w651147.1 hindep w942388
      hpos w619423 j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, w365541⟩ := w819823 k K (n + 1) d c y A R U hinj hy0 hy1 hc w318535 hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, w713276⟩
    obtain ⟨cc, hcc, hlv⟩ := ((w188932 k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨w277002, w055743⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := w760459 k K (n + 1) d y (A.ring w277002 : Set K) (A.z w277002) (A.a w277002) A.D O hy0 (A.w667821 w277002).2
      (fun x hx => w055743 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have w573381 : O.valuation (A.w569275 w277002) = O.valuation (w927390 A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.w569275 w277002) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (w365541 O w277002 w055743 a) _
      _ = O.valuation (w927390 D u) ^ (j + (n + 1) + 3) := by rw [hlv u, w573381, map_mul, mul_pow, mul_comm]

end w439130.w705092.w374723
