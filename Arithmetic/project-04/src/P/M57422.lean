import P.M05259
import P.M28784

noncomputable section

open Set w439130.V.w052580

namespace w439130.w705092.Cone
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

private theorem w977813 {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def w683874 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : v420879 k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.w907786 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.w907786 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem w431450 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : v420879 k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, w683874 A t i ∈ R) : A.w077896 R ∧ ∀ i, t i ∈ R :=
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

private theorem v767216 (φ : w703009 R) : φ.val (0 : K) = 0 := by
  simp only [w703009.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem v422543 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := v939105 φ hs hs'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

private theorem w752245 {d : ℕ} (w : Fin d → K) (φ : w703009 R) :
    w142498 (φ.v821038 (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + w142498 (φ.v821038 w) := by
  simp only [w142498, w703009.v821038, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v767216, v511997]
  simp

end Points

private theorem w935348 [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : v420879 k y' n) {R : Subalgebra k K} (hR : v798222 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, w685947 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : w703009 R, ‖φ.val s‖ ^ 2 * (1 + w142498 (φ.v821038 A.v932159)) ≤ C * w142498 (φ.v821038 y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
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

private theorem w956853 (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (w512847 : Z ≠ 0)
    (w999967 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (w999967 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem w425655 : w795007 := by
  intro hG w786050 w548238 w760459 w105017 w736958 w703352 w819823 k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, w713276, hdom, w102971⟩ := hP
  obtain ⟨w810668, w604278⟩ := ((hG.w107538 k K n).2 D).1 P.len (P.w 4) halg
  have w592256 : w502629 k K n := ⟨_, w604278⟩
  have w121828 : Nonempty (v827334 k K) := w371487 (P.w 4)
  obtain ⟨A, a, l, w604799⟩ := w786050 k K n P w121828 w592256 w713276 hdom
  obtain ⟨c, w066773, w248607, w692792⟩ := w548238 k K n P A a l w604799
  have w083319 : v511422 A.D (P.w 4 ∘ w810668) ≠ 0 := (((hG.w107538 k K n).2 A.D).2.1 w592256 _).1 w604278
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have w067769 : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [w977813]; exact halg
  obtain ⟨s, e', hs, w233894⟩ := hG.w641148 k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) w067769
  obtain ⟨T, hT⟩ := w102971 n A.v932159
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (v511422 A.D (P.w 4 ∘ w810668))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.w207695 k K _ n A.v932159 A.D (w683874 A t) w121828 A.basis A.dual
  obtain ⟨w318535, ht⟩ := w431450 A t R hu
  have w447218 : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have w048101 : s ∈ R := ht (.inr (.inr (.inr 0)))
  have w087550 : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have w627974 : (v511422 A.D (P.w 4 ∘ w810668))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, w836948, w557112⟩, w315002, w362547⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) w447218
  have w060712 := w703352 k K n c P A a l R U w604799 w066773 w248607 w692792 w318535 w447218 hU hm B hn w836948 w557112 w315002
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (w447218 4 p).1) i) i
  obtain ⟨C, hC⟩ := w935348 A hU.w483221 hyR w318535.1 w048101 w233894
  have w654061 : ∀ φ : w703009 R, 0 ≤ w142498 (φ.v821038 (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have w061242 : v034202 (w703009.v821038 (R := R) y) = P.w641148 := funext fun φ => by
    exact congrArg Real.log (w752245 (P.w 4) φ)
  have w619423 : U.w618655 ((e' : ℝ) • P.w641148 - U.α) := w061242 ▸ w508087 U A.v932159 y hU.proj (hU.w998366 s w048101)
    hU.w023062.2.nonempty (fun φ => v422543 φ w048101 w087550 hs)
    (fun φ => by rw [w752245 (P.w 4) φ]; linarith [w654061 φ]) hC
  have w649543 : U.Le 0 P.w641148 := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, v056680.w641148]; exact Real.log_nonneg (by linarith [w654061 φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (v847804 A U c (w569275 A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.v456095 4) + P.w641148 := by
    funext φ
    simp only [target, v056680.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have w466425 : U.w618655 (target A P a U c M j e 1) := by
    rw [htarget]; exact w105017 n e' M e (w703009 R) U _ _ _ hU.w023062 w060712.1 w362547 w649543 w619423
  have hind := (hG.projection k K n R U A.v932159 (P.w 4 ∘ w810668) A.D hU (fun i => (w447218 4 _).1) w083319 w627974).1
  obtain ⟨g, hg, hg0⟩ := w736958 n P.len (w703009 R) U (fun i => w703009.val (P.w 4 i)) w810668 _ hU.w023062
    (fun i => hU.w998366 _ (w447218 4 i).1) hind (w060712.2 M j e 1).1 w466425
  have w498087 : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + v728589 (fun i => w703009.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have w573381 : (fun i => w703009.val (P.w 4 i) φ) = w703009.v821038 (P.w 4) φ := rfl
    simp only [target, v056680.w641148, v728589, w573381, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [w498087] at hg
  obtain ⟨f, hf, w365541⟩ := w819823 k K n c P A a l R U w604799 w066773 w248607 w692792 w318535 w447218 hU hm (M + 1) j e (n + 2)
    ⟨g, (w060712.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.w107538 k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨w277002, w055743⟩ := w066773.1 O hO
  have hz := fun i => (A.w667821 w277002).2.mem i
  obtain ⟨u, hu1, hu2⟩ := w760459 k K n (A.z w277002) (a w277002) A.D O (fun i => ⟨w055743 _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun w144611 hB1 w500740 w702372 p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := w604799 w277002
    exact w956853 O (P.w 2) (P.w 3) (l w277002 2) (l w277002 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => w055743 _ ((hl 3).2 j)) (w055743 _ hq) hd
  · obtain ⟨l', hl'⟩ := w365541 O w277002 w055743 w144611 hB1 w500740 w702372 p
    refine ⟨l', ?_⟩
    have w573381 : O.valuation (w569275 A a w277002) = O.valuation (w927390 A.D u) := hu2.symm
    calc O.valuation (P.w 0 w702372 ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 w702372 ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * w144611 ^ (n + 2) * O.valuation (w569275 A a w277002) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * w144611 ^ (n + 2) * O.valuation (w927390 D u) ^ (M + 1) := by
          rw [hlv u, w573381, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end w439130.w705092.Cone
