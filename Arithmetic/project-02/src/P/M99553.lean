module
public import P.M83298

@[expose] public section

noncomputable section
open Module w351061 Filter w439130.V.w564828.v786994

namespace w439130.V.w564828.v131027.v262492

def w544777 {𝒮 : w192698} (X : w156643 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) : X.K :=
  (Matrix.of fun a k => v a (f k) / f k).det

def w464690 {𝒮 : w192698} (X : w156643 𝒮) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

def w739640 {𝒮 : w192698} (X : w156643 𝒮) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

theorem w910200 {K ι : Type} [Field K] [CharZero K] (t : Finset ι) (d : ι → Derivation ℚ K K) (x : K) :
    (∑ c ∈ t, d c) x = ∑ c ∈ t, d c x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w486278 (expansion : w306177) {𝒮 : w192698} (X : w156643 𝒮) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (w573381 : X.w026923 v) :
    ∃ σ : Fin r → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix (Fin r) (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have w908846 : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have w163131 : ∀ j, ∑ a, g a * v a (X.T j) = 0 := fun j => by
      have := congrFun hg j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, g a • v a) = 0 := by
      have h0 : ∀ x ∈ X.κ, (∑ a, g a • v a) x = 0 := fun x hx => by
        rw [w910200]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, w573381.1 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [w910200]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [w163131 j, zero_smul]
    exact Fintype.linearIndependent_iff.1 w573381.2 g hE
  have hr : V.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card w908846, Fintype.card_fin]
  obtain ⟨ι', p, hp, w477261, hli⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = r := by
    rw [← finrank_span_eq_card hli, w477261, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : Fin r ≃ ι' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (hli.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem w018588 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ]
    {u : κ → Derivation ℚ X.K X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hu : LinearIndependent X.K u)
    (w573381 : LinearIndependent X.K v)
    (w477261 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    ∃ (e : κ ≃ Fin r) (G : Matrix κ κ X.K), G.det ≠ 0 ∧
      ∀ f : κ → X.K, (Matrix.of fun b a => u a (f b) / f b).det = G.det * w544777 X v fun k => f (e.symm k) := by
  have hcard : Fintype.card κ = r := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) w477261
    simp only [finrank_span_eq_card hu, finrank_span_eq_card w573381, Fintype.card_fin] at h
    exact h
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ a, ∃ c : Fin r → X.K, ∑ k, c k • v k = u a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (w477261 ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hmem
  let G : Matrix κ κ X.K := Matrix.of fun a b => g a (e b)
  refine ⟨e, G, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx, w895189⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hx
    refine funext (Fintype.linearIndependent_iff.1 hu x ?_)
    have hcol : ∀ k, ∑ a, x a * g a k = 0 := fun k => by
      have := congrFun w895189 (e.symm k)
      simpa [Matrix.vecMul, dotProduct, G] using this
    calc ∑ a, x a • u a = ∑ a, x a • ∑ k, g a k • v k := by simp_rw [hg]
      _ = ∑ k, (∑ a, x a * g a k) • v k := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hcol k, zero_smul]
  · intro f
    have hM : (Matrix.of fun b a => u a (f b) / f b) =
        ((Matrix.of fun a k => v a (f (e.symm k)) / f (e.symm k)).submatrix e e).transpose * G.transpose := by
      ext b a
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, G]
      rw [← hg a, w910200, Finset.sum_div]
      refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
      rw [Derivation.smul_apply, smul_eq_mul]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, Matrix.det_submatrix_equiv_self, mul_comm]
    rfl

theorem w800987 {𝒮 : w192698} (X : w156643 𝒮) {Φ : Finset X.K} (hΦ : X.w302273 Φ) (m : Fin 3) (j : Fin X.s) :
    w464690 X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2 j).1
  | 1 => exact (hΦ.2 j).2.1
  | 2 => exact (hΦ.2 j).2.2

theorem w796735 {𝒮 : w192698} (X : w156643 𝒮) {Φ : Finset X.K} (hΦ : X.w302273 Φ) (m : Fin 3)
    (j : Fin X.s) : w739640 X m j ≠ 0 := by
  have h0 := hΦ.1 _ (hΦ.2 j).1
  have h1 := hΦ.1 _ (hΦ.2 j).2.1
  have h2 := hΦ.1 _ (hΦ.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

theorem w170117 {𝒮 : w192698} (X : w156643 𝒮) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (w464690 X m j) / w464690 X m j = w739640 X m j * d (X.T j) := by
  match m with
  | 0 => simp [w464690, w739640, div_eq_inv_mul]
  | 1 => simp [w464690, w739640, div_eq_inv_mul]
  | 2 =>
    simp only [w464690, w739640, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

theorem w116256 {𝒮 : w192698} (X : w156643 𝒮) {Φ : Finset X.K} (hΦ : X.w302273 Φ) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} {σ : Fin r → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : Fin r → Fin 3) :
    w544777 X v (fun k => w464690 X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (w464690 X (ch k) (σ k)) / w464690 X (ch k) (σ k)) =
      Matrix.of fun a k => w739640 X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact w170117 X (v a) _ _
  rw [w544777, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => w796735 X hΦ _ _) hσ

theorem w965452 (q : Nat.Primes) (t : ℚ) :
    padicNorm (q : ℕ) t = 1 ∨ padicNorm (q : ℕ) (1 + t) = 1 ∨ padicNorm (q : ℕ) (1 + t⁻¹) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rcases lt_trichotomy (padicNorm (q : ℕ) t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have h' : padicNorm (q : ℕ) t⁻¹ < 1 := by
      rw [← one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h'.ne'), padicNorm.one, max_eq_left h'.le]

theorem w980641 {𝒮 : w192698} (X : w156643 𝒮) (i : ℕ) (w : Option Nat.Primes)
    (h : ∀ j, 𝒮.𝔸.val i (1 + X.ι (X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (1 + (X.ι (X.T j))⁻¹) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) (j : Fin X.s) :
    ∃ m : Fin 3, X.w806907 i w (w464690 X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases w965452 q (𝒮.𝔸.val i (X.ι (X.T j))) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, (h j).1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, (h j).2, h']

theorem w604352 {𝒮 : w192698} (X : w156643 𝒮) (Φ : Finset X.K) (r i : ℕ) (w : Option Nat.Primes) :
    Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} :=
  Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun _ _ h =>
    Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))

theorem w266137 {𝒮 : w192698} (X : w156643 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.w628129 v (f k) a).det = X.ι (w544777 X v f) := by
  rw [w544777, RingHom.map_det]
  rfl

theorem w997271 (w683356 : w110534) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < w440787 w x := by
  rw [← w683356.1]
  exact (v485645 w).pos hx

theorem w528133 (w683356 : w110534) {𝒮 : w192698} (X : w156643 𝒮) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : κ ≃ Fin r)
    (g : 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes)
    (w557112 : ∀ f : κ → Φ, (Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b))).det =
      𝒮.𝔸.val i g * 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f (e.symm k))))
    (hpos : ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)) ≠ 0 ∧ ∀ k, X.w806907 i w (f k)) :
    v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w) = w440787 w (𝒮.𝔸.val i g) * X.w497895 Φ (X.w628129 v) i w ∧
      0 < X.w497895 Φ (X.w628129 v) i w ∧ ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)) ≠ 0 ∧
        X.w497895 Φ (X.w628129 v) i w = w440787 w (𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k))) := by
  classical
  have hL : X.w497895 Φ (X.w628129 v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)},
      v485645 w (𝒮.𝔸.val i (X.ι (w544777 X v f.1))) := by
    simp only [w156643.w497895, w266137, ← w683356.1]
  have := w604352 X Φ r i w
  have hnn : ∀ x, 0 ≤ v485645 w x := fun x => AbsoluteValue.nonneg _ _
  obtain ⟨f₀, hf₀, w130011⟩ := hpos
  let s₀ : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} :=
    ⟨fun k => f₀ k, fun k => ⟨(f₀ k).2, w130011 k⟩⟩
  have : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} := ⟨s₀⟩
  have hbdd := (Set.finite_range fun f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)} =>
      v485645 w (𝒮.𝔸.val i (X.ι (w544777 X v f.1)))).bddAbove
  have w445726 : 0 < X.w497895 Φ (X.w628129 v) i w := by
    rw [hL]
    exact lt_of_lt_of_le ((v485645 w).pos hf₀) (le_ciSup hbdd s₀)
  refine ⟨?_, w445726, ?_⟩
  · rw [← w683356.1 w, hL, Real.mul_iSup_of_nonneg (hnn _)]
    unfold v542752
    have w908846 : ∀ f : κ → Φ, (∀ b, X.w806907 i w (f b)) →
        (Matrix.of fun b a => w581994 X Φ (w380655 X u) i w (f b) a) =
          Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b)) := fun f hf => by
      ext b a
      simp [w581994, w380655, hf b]
    apply le_antisymm
    · refine Real.iSup_le (fun f => ?_) (Real.iSup_nonneg fun _ => mul_nonneg (hnn _) (hnn _))
      by_cases hf : ∀ b, X.w806907 i w (f b)
      · rw [w908846 f hf, w557112 f, map_mul]
        exact le_ciSup_of_le (Set.finite_range _).bddAbove
          ⟨fun k => f (e.symm k), fun k => ⟨(f (e.symm k)).2, hf _⟩⟩ le_rfl
      · obtain ⟨b, hb⟩ := not_forall.1 hf
        rw [Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [w581994, hb], map_zero]
        exact Real.iSup_nonneg fun _ => mul_nonneg (hnn _) (hnn _)
    · refine Real.iSup_le (fun f => ?_) (Real.iSup_nonneg fun _ => hnn _)
      let f' : κ → Φ := fun b => ⟨f.1 (e b), (f.2 (e b)).1⟩
      have hf' : (fun k => ((f' (e.symm k) : Φ) : X.K)) = f.1 := funext fun k => by simp [f']
      refine le_ciSup_of_le (Set.finite_range _).bddAbove f' ?_
      rw [w908846 f' fun b => (f.2 (e b)).2, w557112 f', map_mul, hf']
  · obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite (f := fun f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧
      X.w806907 i w (f k)} => v485645 w (𝒮.𝔸.val i (X.ι (w544777 X v f.1))))
    refine ⟨fun k => ⟨f.1 k, (f.2 k).1⟩, fun h0 => ?_, ?_⟩
    · have h1 : X.w497895 Φ (X.w628129 v) i w = 0 := by
        rw [hL, ← hf]
        exact (congrArg (v485645 w) h0).trans (map_zero _)
      exact w445726.ne' h1
    · rw [hL, ← hf, w683356.1]

theorem w958651 {W F : Type} (N : Finset F) (V c L : W → ℝ) (h : F → W → ℝ) (H : F → ℝ)
    (hV : ∀ w, V w = c w * L w) (hc : ∀ w, 0 < c w) (hL : ∀ w, 0 < L w) (w998525 : ∀ w, ∃ f ∈ N, L w = h f w)
    (w968205 : (Function.support fun w => Real.log (c w)).Finite) (w863149 : ∑ᶠ w, Real.log (c w) = 0)
    (w426617 : ∀ f ∈ N, (Function.support fun w => Real.log (h f w)).Finite)
    (w834938 : ∀ f ∈ N, ∑ᶠ w, |Real.log (h f w)| ≤ H f) :
    (Function.support fun w => Real.log (V w)).Finite ∧ ∑ᶠ w, Real.log (V w) = ∑ᶠ w, Real.log (L w) ∧
      |∑ᶠ w, Real.log (L w)| ≤ ∑ f ∈ N, H f := by
  classical
  have w935347 : (⋃ f ∈ N, Function.support fun w => Real.log (h f w)).Finite :=
    Set.Finite.biUnion N.finite_toSet fun f hf => w426617 f hf
  set S : Finset W := w968205.toFinset ∪ w935347.toFinset with hS
  have w926722 : ∀ f ∈ N, ∀ w, Real.log (h f w) ≠ 0 → w ∈ S := fun f hf w hw => by
    rw [hS, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact Or.inr (Set.mem_biUnion hf hw)
  have w147088 : (Function.support fun w => Real.log (L w)) ⊆ S := by
    intro w hw
    obtain ⟨f, hf, hfw⟩ := w998525 w
    rw [Function.mem_support, hfw] at hw
    exact w926722 f hf w hw
  have w234599 : (Function.support fun w => Real.log (c w)) ⊆ S := by
    intro w hw
    rw [Finset.mem_coe, hS, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl hw
  have w491809 : ∀ w, Real.log (V w) = Real.log (c w) + Real.log (L w) := fun w => by
    rw [hV, Real.log_mul (hc w).ne' (hL w).ne']
  have w361248 : (Function.support fun w => Real.log (V w)) ⊆ S := by
    intro w hw
    by_contra hn
    have h1 : Real.log (c w) = 0 := by
      by_contra h'
      exact hn (w234599 (Function.mem_support.2 h'))
    have h2 : Real.log (L w) = 0 := by
      by_contra h'
      exact hn (w147088 (Function.mem_support.2 h'))
    exact (Function.mem_support.1 hw) (by rw [w491809, h1, h2, add_zero])
  refine ⟨S.finite_toSet.subset w361248, ?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset _ w361248, finsum_eq_sum_of_support_subset _ w147088]
    simp only [w491809, Finset.sum_add_distrib]
    rw [← finsum_eq_sum_of_support_subset _ w234599, w863149, zero_add]
  · rw [finsum_eq_sum_of_support_subset _ w147088]
    calc |∑ w ∈ S, Real.log (L w)| ≤ ∑ w ∈ S, |Real.log (L w)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ S, ∑ f ∈ N, |Real.log (h f w)| := Finset.sum_le_sum fun w _ => by
          obtain ⟨f, hf, hfw⟩ := w998525 w
          rw [hfw]
          exact Finset.single_le_sum (f := fun f => |Real.log (h f w)|) (fun _ _ => abs_nonneg _) hf
      _ = ∑ f ∈ N, ∑ w ∈ S, |Real.log (h f w)| := Finset.sum_comm
      _ ≤ ∑ f ∈ N, H f := Finset.sum_le_sum fun f hf => by
          rw [← finsum_eq_sum_of_support_subset (fun w => |Real.log (h f w)|) fun w hw =>
            w926722 f hf w (abs_ne_zero.1 (Function.mem_support.1 hw))]
          exact w834938 f hf

theorem w194033 {U : Ultrafilter ℕ} {φ : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ i in U, |φ i| ≤ B) :
    ∃ x, Tendsto φ U (nhds x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (Ultrafilter.map φ U) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [h] with i hi
    exact abs_le.1 hi)
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

end w439130.V.w564828.v131027.v262492

namespace w439130.V.w564828.v131027
open v262492

theorem w600653 : w274403 := by
  intro values w683356 expansion 𝒮 X Φ κ _ _ u r v hΦ hu w573381 w477261
  classical
  obtain ⟨e, G, hG, w577635⟩ := w018588 X hu.2 w573381.2 w477261
  obtain ⟨σ, hσ⟩ := w486278 expansion X w573381
  obtain ⟨-, -, hinv, w713276, -, -, -, w552294⟩ := values _ _ _ 𝒮.𝔸
  have w926895 : ∀ᶠ i in 𝒮.U, ∀ f : κ → Φ, (Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b))).det =
      𝒮.𝔸.val i (X.ι G.det) * 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f (e.symm k))) := by
    refine Filter.eventually_all.2 fun f => ?_
    have h3 := w577635 fun b => (f b : X.K)
    beta_reduce at h3
    filter_upwards [w552294 κ (X.ι.mapMatrix (Matrix.of fun b a => u a (f b) / f b)),
      𝒮.𝔸.val_mul (X.ι G.det) (X.ι (w544777 X v fun k => f (e.symm k)))] with i h1 h2
    rw [← h2, ← map_mul, ← h3, RingHom.map_det, h1]
    rfl
  have E2 : ∀ᶠ i in 𝒮.U, ∀ f : Fin r → Φ, w544777 X v (fun k => (f k : X.K)) ≠ 0 →
      𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)) ≠ 0 := by
    refine Filter.eventually_all.2 fun f => ?_
    by_cases h : w544777 X v (fun k => (f k : X.K)) = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [w713276 _ ((map_ne_zero X.ι).2 h)] with i hi _ using hi
  have w209888 : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (1 + X.ι (X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (1 + (X.ι (X.T j))⁻¹) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)), 𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹,
      hinv (X.ι (X.T j))] with i h1 h2 h3 h4
    exact ⟨by rw [h2, h1], by rw [h3, h1, h4]⟩
  choose C hC using fun f : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (w544777 X v fun k => f k))
  have w608183 : ∀ᶠ i in 𝒮.U, ∀ f : Fin r → Φ,
      ht (𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k))) ≤ C f * 𝒮.J i := Filter.eventually_all.2 hC
  have key : ∀ᶠ i in 𝒮.U, ((∀ w, 0 < v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w)) ∧
      (Function.support fun w => Real.log (v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w))).Finite) ∧
      w927390 X Φ u i = ∑ᶠ w, Real.log (X.w497895 Φ (X.w628129 v) i w) ∧
      |∑ᶠ w, Real.log (X.w497895 Φ (X.w628129 v) i w)| ≤ (∑ f, 2 * |C f|) * 𝒮.J i := by
    filter_upwards [w926895, E2, w209888, w608183, w713276 _ ((map_ne_zero X.ι).2 hG), 𝒮.tendsto.eventually_ge_atTop 1]
      with i h1 h2 h3 h4 w736210 w513829
    have hpos : ∀ w, ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)) ≠ 0 ∧
        ∀ k, X.w806907 i w (f k) := fun w => by
      choose m hm using w980641 X i w h3
      exact ⟨fun k => ⟨w464690 X (m (σ k)) (σ k), w800987 X hΦ _ _⟩,
        h2 _ (w116256 X hΦ hσ fun k => m (σ k)), fun k => hm _⟩
    have hloc := fun w => w528133 w683356 X Φ u v e (X.ι G.det) i w h1 (hpos w)
    let N : Finset (Fin r → Φ) :=
      Finset.univ.filter fun f => 𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)) ≠ 0
    obtain ⟨hfin, hsum, hbound⟩ := w958651 N
      (fun w => v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w)) (fun w => w440787 w (𝒮.𝔸.val i (X.ι G.det)))
      (fun w => X.w497895 Φ (X.w628129 v) i w) (fun f w => w440787 w (𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k))))
      (fun f => 2 * ht (𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k))))
      (fun w => (hloc w).1) (fun w => w997271 w683356 w w736210) (fun w => (hloc w).2.1)
      (fun w => by
        obtain ⟨f, hf, hfw⟩ := (hloc w).2.2
        exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩, hfw⟩)
      (w683356.2.2 _ w736210).1 (w683356.2.2 _ w736210).2.1
      (fun f hf => (w683356.2.2 _ (Finset.mem_filter.1 hf).2).1)
      (fun f hf => (w683356.2.2 _ (Finset.mem_filter.1 hf).2).2.2)
    refine ⟨⟨fun w => ?_, hfin⟩, hsum, hbound.trans ?_⟩
    · rw [(hloc w).1]
      exact mul_pos (w997271 w683356 w w736210) (hloc w).2.1
    · calc ∑ f ∈ N, 2 * ht (𝒮.𝔸.val i (X.ι (w544777 X v fun k => f k)))
          ≤ ∑ f ∈ N, 2 * |C f| * 𝒮.J i := Finset.sum_le_sum fun f _ => by
            have := mul_le_mul_of_nonneg_right (le_abs_self (C f)) (by linarith : (0 : ℝ) ≤ 𝒮.J i)
            linarith [h4 f]
        _ ≤ ∑ f, 2 * |C f| * 𝒮.J i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun f _ _ => mul_nonneg (by positivity) (by linarith)
        _ = (∑ f, 2 * |C f|) * 𝒮.J i := by rw [Finset.sum_mul]
  have hbdd : ∀ᶠ i in 𝒮.U, |(∑ᶠ w, Real.log (X.w497895 Φ (X.w628129 v) i w)) / 𝒮.J i| ≤ ∑ f, 2 * |C f| := by
    filter_upwards [key, 𝒮.tendsto.eventually_ge_atTop 1] with i hi w513829
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 𝒮.J i), div_le_iff₀ (by linarith)]
    exact hi.2.2
  obtain ⟨x, hx⟩ := w194033 hbdd
  have hvol : X.w907786 Φ (X.w628129 v) = x := hx.limsup_eq
  refine ⟨key.mono fun i hi => hi.1, ?_⟩
  rw [hvol]
  refine hx.congr' ?_
  filter_upwards [key] with i hi
  rw [hi.2.1]

end w439130.V.w564828.v131027
