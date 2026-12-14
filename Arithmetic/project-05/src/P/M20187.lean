module
public import P.M03149

@[expose] public section

namespace w439130.V.w564828.w501200.v262492
open NumberField Filter v651840 v786994 Matrix

theorem w101943 {K : Type} [Field K] {r s : ℕ} (N : Matrix (Fin r) (Fin s) K)
    (hN : LinearIndependent K N) : ∃ J : Fin r → Fin s, (N.submatrix id J).det ≠ 0 := by
  obtain ⟨κ, a, ha, w217862, hli⟩ : ∃ (κ : Type) (a : κ → Fin s), Function.Injective a ∧
      Submodule.span K (Set.range (N.col ∘ a)) = Submodule.span K (Set.range N.col) ∧
      LinearIndependent K (N.col ∘ a) := exists_linearIndependent' K N.col
  have w908846 : LinearIndependent K N.row := hN
  have hrank : N.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card w908846, Fintype.card_fin]
  have htop : Submodule.span K (Set.range N.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [w217862, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (N.submatrix id (a ∘ e)).col := by
    have := hli.comp e e.injective
    convert this using 1
    funext k x
    rfl
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

theorem w515903 {𝒮 : w192698} (X : w156643 𝒮) (expansion : w306177) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (w573381 : X.w026923 v) :
    LinearIndependent X.K (Matrix.of fun a j => v a (X.T j)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have w606663 : ∀ x, (∑ a, g a • v a) x = ∑ a, g a * v a x := fun x => by
    rw [show (∑ a, g a • v a) x = Derivation.coeFnAddMonoidHom (∑ a, g a • v a) x from rfl, map_sum,
      Finset.sum_apply]
    simp [Derivation.smul_apply]
  have hE := expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (∑ a, g a • v a)
    (fun x hx => by rw [w606663]; exact Finset.sum_eq_zero fun a _ => by rw [w573381.1 a x hx, mul_zero])
  have h0 : ∑ a, g a • v a = 0 := by
    rw [hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.zero_apply] at hj
    rw [w606663, hj, zero_smul]
  exact Fintype.linearIndependent_iff.1 w573381.2 g h0

theorem w267437 {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t) / (1 + t) = t / (1 + t) * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add]
  field_simp

theorem w798161 {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t⁻¹) / (1 + t⁻¹) = -(1 + t)⁻¹ * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
  have h : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
  rw [h]
  field_simp

theorem w236668 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (f g c : Fin r → K) (h : ∀ a k, v a (f k) / f k = c k * (v a (g k) / g k)) :
    w693344 v f = (∏ k, c k) * w693344 v g := by
  unfold w693344
  rw [← det_mul_row]
  congr 1
  ext a k
  simp only [of_apply, h]

theorem w617550 (q : ℕ) [Fact q.Prime] {t : ℚ} (ht : t ≠ 0) :
    padicNorm q t = 1 ∨ padicNorm q (1 + t) = 1 ∨ padicNorm q (1 + t⁻¹) = 1 := by
  rcases lt_trichotomy (padicNorm q t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have hinv : padicNorm q t⁻¹ < 1 := by
      rw [inv_eq_one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact hinv.ne'), padicNorm.one, max_eq_left hinv.le]

theorem w233267 (w : Option Nat.Primes) : w440787 w 0 = 0 := by
  cases w <;> simp [w440787]

theorem w997271 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < w440787 w x := by
  cases w with
  | none => simpa [w440787] using hx
  | some q =>
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (padicNorm.nonzero hx).symm
    simpa [w440787] using h

theorem w266137 {𝒮 : w192698} (X : w156643 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.w628129 v (f k) a).det = X.ι (w693344 v f) := by
  rw [w693344, RingHom.map_det]
  rfl

theorem w517927 {𝒮 : w192698} (X : w156643 𝒮) {Φ : Finset X.K} (hΦ : X.w302273 Φ) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (i : ℕ) (w : Option Nat.Primes) (j : Fin X.s)
    (h0 : 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0)
    (h1 : 𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)))
    (h2 : 𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) :
    ∃ c l : X.K, c ∈ Φ ∧ X.w806907 i w c ∧ l ≠ 0 ∧ ∀ a, v a c / c = l * (v a (X.T j) / X.T j) := by
  obtain ⟨w713276, hT⟩ := hΦ
  obtain ⟨hm0, hm1, w304552⟩ := hT j
  have ht : X.T j ≠ 0 := w713276 _ hm0
  have w038255 : 1 + X.T j ≠ 0 := w713276 _ hm1
  have w547274 : X.w806907 i w (X.T j) → ∃ c l : X.K, c ∈ Φ ∧ X.w806907 i w c ∧ l ≠ 0 ∧
      ∀ a, v a c / c = l * (v a (X.T j) / X.T j) :=
    fun h => ⟨X.T j, 1, hm0, h, one_ne_zero, fun a => (one_mul _).symm⟩
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rcases w617550 (q : ℕ) h0 with h | h | h
    · refine w547274 fun q' hq' _ => ?_
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (X.T j))) : ℚ) : ℝ) = 1
      rw [h]; simp
    · refine ⟨1 + X.T j, X.T j / (1 + X.T j), hm1, fun q' hq' _ => ?_, div_ne_zero ht w038255,
        fun a => w267437 _ ht w038255⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + X.T j))) : ℚ) : ℝ) = 1
      rw [h1, h]; simp
    · refine ⟨1 + (X.T j)⁻¹, -(1 + X.T j)⁻¹, w304552, fun q' hq' _ => ?_, neg_ne_zero.2 (inv_ne_zero w038255),
        fun a => w798161 _ ht w038255⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹))) : ℚ) : ℝ) = 1
      rw [h2, h]; simp
  · push_neg at hw
    exact w547274 fun q hq w880555 => absurd (hw q hq) w880555

theorem w069079 {𝒮 : w192698} (X : w156643 𝒮) {Φ : Finset X.K} {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (i : ℕ) (w : Option Nat.Primes) (w579418 : 𝒮.𝔸.val i 0 = 0)
    (w107972 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → w693344 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (w693344 v f)) ≠ 0)
    (hex : ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) ∧ w693344 v f ≠ 0) :
    0 < X.w497895 Φ (X.w628129 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) ∧ w693344 v f ≠ 0 ∧
        X.w497895 Φ (X.w628129 v) i w = w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) →
        w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f))) ≤ X.w497895 Φ (X.w628129 v) i w := by
  have hvol : X.w497895 Φ (X.w628129 v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)},
      w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f.1))) := by
    simp only [w156643.w497895, w266137]
  rw [hvol]
  let m : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} → ℝ :=
    fun f => w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f.1)))
  haveI : Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} :=
    Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun f g h =>
      Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  obtain ⟨w085608, w029106, hj0⟩ := hex
  haveI : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} := ⟨⟨w085608, w029106⟩⟩
  have hle : ∀ f, m f ≤ ⨆ f, m f := fun f => le_ciSup (Set.finite_range m).bddAbove f
  have hpos : 0 < ⨆ f, m f := (w997271 w (w107972 w085608 (fun k => (w029106 k).1) hj0)).trans_le (hle ⟨w085608, w029106⟩)
  obtain ⟨f1, hf1⟩ := exists_eq_ciSup_of_finite (f := m)
  refine ⟨hpos, ⟨f1.1, f1.2, fun h => ?_, hf1.symm⟩, fun f hf => hle ⟨f, hf⟩⟩
  rw [← hf1] at hpos
  simp only [m, h, map_zero, w579418, w233267, lt_self_iff_false] at hpos

end w439130.V.w564828.w501200.v262492

namespace w439130.V.w564828.w501200
open Filter v651840 v786994 Matrix v262492

theorem w279913 : w205380 := by
  intro values expansion product 𝒮 X Φ r v hΦ w573381
  classical
  obtain ⟨hq, -, hinv, w713276, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨J, w513829⟩ := w101943 _ (w515903 X expansion w573381)
  have w404670 : ∀ j, X.T j ≠ 0 := fun j => hΦ.1 _ (hΦ.2 j).1
  have w758730 : w693344 v (X.T ∘ J) ≠ 0 := by
    have h : w693344 v (X.T ∘ J) =
        (∏ k, (X.T (J k))⁻¹) * ((Matrix.of fun a j => v a (X.T j)).submatrix id J).det := by
      unfold w693344
      rw [← det_mul_row]
      congr 1
      ext a k
      simp [div_eq_mul_inv, mul_comm]
    rw [h]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (w404670 _)) w513829
  let jac : (Fin r → Φ) → X.K := fun g => w693344 v fun k => (g k : X.K)
  let S : Finset (Fin r → Φ) := Finset.univ.filter fun g => jac g ≠ 0
  choose C hC using fun g : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (jac g))
  refine ⟨∑ g ∈ S, 2 * C g, ?_⟩
  have w733208 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i hi
    simpa using hi
  have w250660 : ∀ᶠ i in 𝒮.U, ∀ g ∈ S, 𝒮.𝔸.val i (X.ι (jac g)) ≠ 0 ∧
      w351061.ht (𝒮.𝔸.val i (X.ι (jac g))) ≤ C g * 𝒮.J i := by
    refine (Filter.eventually_all_finset S).2 fun g hg => ?_
    have hg' : jac g ≠ 0 := (Finset.mem_filter.1 hg).2
    filter_upwards [w713276 _ ((map_ne_zero X.ι).2 hg'), hC g] with i h1 h2
    exact ⟨h1, h2⟩
  have w801414 : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0 ∧
      𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [w713276 _ ((map_ne_zero X.ι).2 (w404670 j)), 𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)),
      𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹, hinv (X.ι (X.T j))] with i h0 h1 h2 h3 h4
    refine ⟨h0, ?_, ?_⟩
    · rw [map_add, map_one, h2, h1]
    · rw [map_add, map_one, map_inv₀, h3, h1, h4]
  filter_upwards [w733208, w250660, w801414] with i h0 hS hT
  have w107972 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → w693344 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (w693344 v f)) ≠ 0 :=
    fun f hf hj => (hS (fun k => ⟨f k, hf k⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1
  have hex : ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) ∧ w693344 v f ≠ 0 := by
    intro w
    choose c l hc using fun k =>
      w517927 X hΦ v i w (J k) (hT (J k)).1 (hT (J k)).2.1 (hT (J k)).2.2
    refine ⟨c, fun k => ⟨(hc k).1, (hc k).2.1⟩, ?_⟩
    rw [w236668 v c (X.T ∘ J) l fun a k => (hc k).2.2.2 a]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hc k).2.2.1) w758730
  have hloc := fun w => w069079 X v i w h0 w107972 (hex w)
  have w816570 : ∀ w, ∃ g ∈ S, X.w497895 Φ (X.w628129 v) i w = w440787 w (𝒮.𝔸.val i (X.ι (jac g))) := by
    intro w
    obtain ⟨f, hf, hj, heq⟩ := (hloc w).2.1
    exact ⟨fun k => ⟨f k, (hf k).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, heq⟩
  have hfin : ∀ g ∈ S, (Function.support fun w => Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g))))).Finite :=
    fun g hg => (product _ (hS g hg).1).1
  let P : Finset (Option Nat.Primes) := S.attach.biUnion fun g => (hfin g.1 g.2).toFinset
  have hmem : ∀ g (hg : g ∈ S) w, Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g)))) ≠ 0 → w ∈ P :=
    fun g hg w hw => Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, (hfin g hg).mem_toFinset.2 hw⟩
  have hsupp : (Function.support fun w => Real.log (X.w497895 Φ (X.w628129 v) i w)) ⊆ P := by
    intro w hw
    obtain ⟨g, hg, heq⟩ := w816570 w
    rw [Function.mem_support, heq] at hw
    exact hmem g hg w hw
  refine ⟨fun w => hloc w, P.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc |∑ w ∈ P, Real.log (X.w497895 Φ (X.w628129 v) i w)|
      ≤ ∑ w ∈ P, |Real.log (X.w497895 Φ (X.w628129 v) i w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ P, ∑ g ∈ S, |Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g))))| := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨g, hg, heq⟩ := w816570 w
        rw [heq]
        exact Finset.single_le_sum (f := fun g => |Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g))))|)
          (fun _ _ => abs_nonneg _) hg
    _ = ∑ g ∈ S, ∑ w ∈ P, |Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g))))| := Finset.sum_comm
    _ ≤ ∑ g ∈ S, 2 * C g * 𝒮.J i := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hsub : (Function.support fun w => |Real.log (w440787 w (𝒮.𝔸.val i (X.ι (jac g))))|) ⊆ P := by
          intro w hw
          rw [Function.mem_support, abs_ne_zero] at hw
          exact hmem g hg w hw
        rw [← finsum_eq_sum_of_support_subset _ hsub]
        have h2 := (product _ (hS g hg).1).2.2
        have h3 := (hS g hg).2
        rw [mul_assoc]
        linarith
    _ = (∑ g ∈ S, 2 * C g) * 𝒮.J i := by rw [Finset.sum_mul]

end w439130.V.w564828.w501200
