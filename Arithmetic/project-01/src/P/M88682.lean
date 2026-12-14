module
public import P.M53833

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open _root_.w439130.w611278.Dual
open scoped NNReal

namespace w037547

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω]

private def w396976 (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω) (K₁ : Subfield F)
    (K₂ : Subfield E) : Set Ω :=
  a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1}

private def w808210 (s : w267866) (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) {n : ℕ} (z : Fin n → F) : Prop :=
  ∀ c : Fin n → w687479, w (a (∑ k, c k • z k)) = Finset.univ.sup fun k => s.v (c k)

private def w999710 (s : w267866) (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) (L : Subfield w687479) {n : ℕ}
    (z : Fin n → F) (y : F) : Prop :=
  ∃ d : Fin n → w687479, (∀ k, d k ∈ L ∧ s.v (d k) ≤ 1) ∧ w (a (y - ∑ k, d k • z k)) < 1

private theorem w082650 {n : ℕ} (f : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup f = f 0 ⊔ Finset.univ.sup fun k : Fin n => f k.succ := by
  rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl

private theorem v210575 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) (a : F →ₐ[w687479] Ω) (c : w687479) (y : F) :
    w (a (c • y)) = s.v c * w (a y) := by
  rw [map_smul, Algebra.smul_def, map_mul, hw.1]

private theorem w081328 {s : w267866} {G : Type} [Field G] [Algebra w687479 G] {v : Valuation G ℝ≥0}
    {K : Subfield G} {π : w687479} (h : w302273 s v K π) {x : G} (hx : x ∈ K) (hlt : v x < 1) : v x ≤ s.v π := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨n, hn⟩ := h.2.2.2 x hx h0
  have hp : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h.2.1)
  rw [hn] at hlt ⊢
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at hlt ⊢
    rcases m with _ | m
    · simp at hlt
    · exact pow_le_of_le_one hp.le h.2.2.1.le (Nat.succ_ne_zero m)
  · rw [zpow_negSucc] at hlt
    exact absurd hlt (not_lt.2 ((one_le_inv₀ (pow_pos hp _)).2 (pow_le_one₀ hp.le h.2.2.1.le)))

private theorem w409602 {s : w267866} {L : Subfield w687479} (hL : w223414 s L) (c : w687479) :
    ∃ d ∈ L, s.v d ≤ 1 ∧ (s.v c ≤ 1 → s.v (c - d) < 1) := by
  by_cases hc : s.v c ≤ 1
  · obtain ⟨d, hd, h⟩ := hL c hc
    refine ⟨d, hd, ?_, fun _ => h⟩
    have : d = c - (c - d) := by ring
    rw [this]; exact (Valuation.map_sub _ _ _).trans (max_le hc h.le)
  · exact ⟨0, zero_mem _, by simp, fun h => absurd h hc⟩

private theorem w855954 {s : w267866} {w : Valuation Ω ℝ≥0} {a : F →ₐ[w687479] Ω}
    {L : Subfield w687479} (hL : w223414 s L) {n : ℕ} {z : Fin n → F} (hz : w808210 s w a z) {y : F}
    (hy : w (a y) ≤ 1) (hn : ¬ w999710 s w a L z y) (c : Fin n → w687479) (hc : ∀ k, s.v (c k) ≤ 1) :
    w (a (y - ∑ k, c k • z k)) = 1 := by
  choose ρ w586594 w653026 hρ using w409602 hL
  have w740289 : w (a (∑ k, (c k - ρ (c k)) • z k)) < 1 := by
    rw [hz]; exact (Finset.sup_lt_iff (by simp)).2 fun k _ => hρ _ (hc k)
  have w313712 : w (a (y - ∑ k, ρ (c k) • z k)) = 1 := by
    refine le_antisymm ?_ (not_lt.1 fun h => hn ⟨fun k => ρ (c k), fun k => ⟨w586594 _, w653026 _⟩, h⟩)
    rw [map_sub]
    refine (Valuation.map_sub _ _ _).trans (max_le hy ?_)
    rw [hz]; exact Finset.sup_le fun k _ => w653026 _
  have : y - ∑ k, c k • z k = (y - ∑ k, ρ (c k) • z k) - ∑ k, (c k - ρ (c k)) • z k := by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [this, map_sub, Valuation.map_sub_eq_of_lt_left _ (by rw [w313712]; exact w740289), w313712]

private theorem w091300 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) {a : F →ₐ[w687479] Ω}
    {n : ℕ} {z : Fin n → F} (hz : w808210 s w a z) {y : F} (hy : w (a y) ≤ 1)
    (w965006 : ∀ c : Fin n → w687479, (∀ k, s.v (c k) ≤ 1) → w (a (y - ∑ k, c k • z k)) = 1) :
    w808210 s w a (Fin.cons y z : Fin (n + 1) → F) := by
  intro c
  rw [Fin.sum_univ_succ, w082650]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hM := hz fun k => c k.succ
  by_cases h0 : c 0 = 0
  · rw [h0, zero_smul, zero_add, hM, map_zero]; simp
  by_cases hle : (Finset.univ.sup fun k : Fin n => s.v (c k.succ)) ≤ s.v (c 0)
  · have hc0 : s.v (c 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    have key := w965006 (fun k => -(c k.succ / c 0)) fun k => by
      rw [Valuation.map_neg, map_div₀]
      exact div_le_one_of_le₀ ((Finset.le_sup (f := fun k : Fin n => s.v (c k.succ)) (Finset.mem_univ k)).trans hle)
        zero_le
    have : c 0 • y + ∑ k, c k.succ • z k = c 0 • (y - ∑ k, -(c k.succ / c 0) • z k) := by
      rw [smul_sub, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ h0, neg_smul, neg_neg]
    rw [this, v210575 hw, key, mul_one, sup_eq_left.2 hle]
  · rw [not_le] at hle
    rw [map_add, Valuation.map_add_eq_of_lt_right, hM, sup_eq_right.2 hle.le]
    rw [hM, v210575 hw]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy) hle

private theorem w577525 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) (a : F →ₐ[w687479] Ω)
    {L : Subfield w687479} (hL : w223414 s L) {K₁ : Subfield F} {ι : Type} (x : ι → F)
    (hx : ∀ i, x i ∈ K₁ ∧ w (a (x i)) ≤ 1) (T : Finset ι) :
    ∃ (n : ℕ) (z : Fin n → F), (∀ k, z k ∈ K₁ ∧ w (a (z k)) ≤ 1) ∧ w808210 s w a z ∧ ∀ i ∈ T, w999710 s w a L z (x i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun k => k.elim0, fun c => by simp, by simp⟩
  | insert i T _ ih =>
    obtain ⟨n, z, hz, ho, hT⟩ := ih
    by_cases happ : w999710 s w a L z (x i)
    · refine ⟨n, z, hz, ho, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [happ, hT j hj]
    · refine ⟨n + 1, Fin.cons (x i) z, fun k => Fin.cases (by simpa using hx i) (fun k => by simpa using hz k) k,
        w091300 hw ho (hx i).2 (w855954 hL ho (hx i).2 happ), fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine ⟨Fin.cons 1 0, fun k => Fin.cases ⟨one_mem _, by simp⟩ (fun k => ⟨by simp [zero_mem], by simp⟩) k, ?_⟩
        simp [Fin.sum_univ_succ]
      · obtain ⟨d, hd, hlt⟩ := hT j hj
        refine ⟨Fin.cons 0 d, fun k => Fin.cases ⟨zero_mem _, by simp⟩ (fun k => by simpa using hd k) k, ?_⟩
        simpa [Fin.sum_univ_succ] using hlt

private theorem w166609 {w : Valuation Ω ℝ≥0} {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} {K₁ : Subfield F}
    {K₂ : Subfield E} {r : Ω} (hr : r ∈ Subring.closure (w396976 w a b K₁ K₂)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F) (y : ι → E), (∀ i, x i ∈ K₁ ∧ w (a (x i)) ≤ 1) ∧
      (∀ i, y i ∈ K₂ ∧ w (b (y i)) ≤ 1) ∧ r = ∑ i, a (x i) * b (y i) := by
  induction hr using Subring.closure_induction with
  | mem r hr =>
    rcases hr with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨Unit, inferInstance, fun _ => x, fun _ => 1, fun _ => hx, fun _ => ⟨one_mem _, by simp⟩, by simp⟩
    · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => y, fun _ => ⟨one_mem _, by simp⟩, fun _ => hy, by simp⟩
  | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, by simp⟩
  | one => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => ⟨one_mem _, by simp⟩,
      fun _ => ⟨one_mem _, by simp⟩, by simp⟩
  | add r r' _ _ ih ih' =>
    obtain ⟨ι, _, x, y, hx, hy, rfl⟩ := ih
    obtain ⟨κ, _, x', y', hx', hy', rfl⟩ := ih'
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim x x', Sum.elim y y', Sum.forall.2 ⟨hx, hx'⟩, Sum.forall.2 ⟨hy, hy'⟩,
      by simp [Fintype.sum_sum_type]⟩
  | neg r _ ih =>
    obtain ⟨ι, _, x, y, hx, hy, rfl⟩ := ih
    exact ⟨ι, inferInstance, fun i => -x i, y, fun i => ⟨neg_mem (hx i).1, by simpa using (hx i).2⟩, hy,
      by simp [Finset.sum_neg_distrib]⟩
  | mul r r' _ _ ih ih' =>
    obtain ⟨ι, _, x, y, hx, hy, rfl⟩ := ih
    obtain ⟨κ, _, x', y', hx', hy', rfl⟩ := ih'
    refine ⟨ι × κ, inferInstance, fun p => x p.1 * x' p.2, fun p => y p.1 * y' p.2,
      fun p => ⟨mul_mem (hx p.1).1 (hx' p.2).1, by rw [map_mul, map_mul]; exact mul_le_one' (hx p.1).2 (hx' p.2).2⟩,
      fun p => ⟨mul_mem (hy p.1).1 (hy' p.2).1, by rw [map_mul, map_mul]; exact mul_le_one' (hy p.1).2 (hy' p.2).2⟩,
      ?_⟩
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [map_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem w439618 {w : Valuation Ω ℝ≥0} {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} {K₁ : Subfield F}
    {K₂ : Subfield E} {r : Ω} (hr : r ∈ Subring.closure (w396976 w a b K₁ K₂)) : w r ≤ 1 := by
  have h : Subring.closure (w396976 w a b K₁ K₂) ≤ w.integer := Subring.closure_le.2 (by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [hx.2, hy.2])
  exact h hr

private theorem w827283 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω}
    (w559697 : v810589 s w a b) {L : Subfield w687479} (hL : w223414 s L) {K₁ : Subfield F} {K₂ : Subfield E}
    {π π₂ : w687479} (hπ : π ∈ L) (h₁ : ∀ c ∈ L, algebraMap w687479 F c ∈ K₁) (h₂ : ∀ c ∈ L, algebraMap w687479 E c ∈ K₂)
    (hl₁ : w302273 s (w578634 w a) K₁ π) (hl₂ : w302273 s (w578634 w b) K₂ π₂) {ι : Type} [Fintype ι] (x : ι → F)
    (y : ι → E) (hx : ∀ i, x i ∈ K₁ ∧ w (a (x i)) ≤ 1) (hy : ∀ i, y i ∈ K₂ ∧ w (b (y i)) ≤ 1) :
    w (∑ i, a (x i) * b (y i)) = 1 ∨ ∃ r ∈ Subring.closure (w396976 w a b K₁ K₂),
      ∑ i, a (x i) * b (y i) = algebraMap w687479 Ω π₂ * r := by
  classical
  obtain ⟨n, z, hz, ho, happ⟩ := w577525 hw a hL x hx Finset.univ
  choose d hd hlt using fun i => happ i (Finset.mem_univ i)
  obtain ⟨r, hr⟩ : ∃ r : ι → F, r = fun i => x i - ∑ k, d i k • z k := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → E, e = fun k => ∑ i, algebraMap w687479 E (d i k) * y i := ⟨_, rfl⟩
  have w922055 : ∀ i, r i ∈ K₁ := fun i => by
    rw [hr]
    exact sub_mem (hx i).1 (sum_mem fun k _ => by rw [Algebra.smul_def]; exact mul_mem (h₁ _ (hd i k).1) (hz k).1)
  have hr1 : ∀ i, w (a (r i)) < 1 := fun i => by rw [hr]; exact hlt i
  have w185869 : ∀ k, e k ∈ K₂ := fun k => by
    rw [he]; exact sum_mem fun i _ => mul_mem (h₂ _ (hd i k).1) (hy i).1
  have he1 : ∀ k, w (b (e k)) ≤ 1 := fun k => by
    simp only [he, map_sum]
    refine w.map_sum_le fun i _ => ?_
    rw [map_mul, map_mul, AlgHom.commutes, hw.1]; exact mul_le_one' (hd i k).2 (hy i).2
  have w257099 : ∑ i, a (∑ k, d i k • z k) * b (y i) = ∑ k, a (z k) * b (e k) := by
    simp only [he, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hsplit : ∑ i, a (x i) * b (y i) = ∑ i, a (r i) * b (y i) + ∑ k, a (z k) * b (e k) := by
    rw [← w257099, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, map_sub]; ring
  have hP : w (∑ i, a (r i) * b (y i)) < 1 :=
    w.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i).2) (hr1 i)
  have hQ := w559697 n z ho e
  by_cases hsup : (Finset.univ.sup fun k => w (b (e k))) < 1
  · right
    have w236690 : s.v π ≤ s.v π₂ := by
      have h := w081328 hl₂ (h₂ π hπ) (by
        show w (b (algebraMap w687479 E π)) < 1
        rw [AlgHom.commutes, hw.1]; exact hl₁.2.2.1)
      change w (b (algebraMap w687479 E π)) ≤ s.v π₂ at h
      rwa [AlgHom.commutes, hw.1] at h
    have hP0 : algebraMap w687479 Ω π ≠ 0 := (map_ne_zero _).2 hl₁.2.1
    have w672357 : algebraMap w687479 Ω π₂ ≠ 0 := (map_ne_zero _).2 hl₂.2.1
    refine ⟨∑ i, a (r i / algebraMap w687479 F π) * b (y i) * b (algebraMap w687479 E (π / π₂)) +
      ∑ k, a (z k) * b (e k / algebraMap w687479 E π₂), add_mem (sum_mem fun i _ => mul_mem (mul_mem ?_ ?_) ?_)
        (sum_mem fun k _ => mul_mem ?_ ?_), ?_⟩
    · refine Subring.subset_closure (Or.inl ⟨_, ⟨div_mem (w922055 i) hl₁.1, ?_⟩, rfl⟩)
      rw [map_div₀, map_div₀, AlgHom.commutes, hw.1]
      exact div_le_one_of_le₀ (w081328 hl₁ (w922055 i) (hr1 i)) zero_le
    · exact Subring.subset_closure (Or.inr ⟨_, hy i, rfl⟩)
    · refine Subring.subset_closure (Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩)
      · rw [map_div₀]; exact div_mem (h₂ π hπ) hl₂.1
      · rw [AlgHom.commutes, hw.1, map_div₀]; exact div_le_one_of_le₀ w236690 zero_le
    · exact Subring.subset_closure (Or.inl ⟨_, hz k, rfl⟩)
    · refine Subring.subset_closure (Or.inr ⟨_, ⟨div_mem (w185869 k) hl₂.1, ?_⟩, rfl⟩)
      have hk : w (b (e k)) < 1 := (Finset.sup_lt_iff (by simp)).1 hsup k (Finset.mem_univ k)
      rw [map_div₀, map_div₀, AlgHom.commutes, hw.1]
      exact div_le_one_of_le₀ (w081328 hl₂ (w185869 k) hk) zero_le
    · rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
      · simp only [map_div₀, AlgHom.commutes]; field_simp
      · simp only [map_div₀, AlgHom.commutes]; field_simp
  · left
    have w168018 : (Finset.univ.sup fun k => w (b (e k))) = 1 :=
      le_antisymm (Finset.sup_le fun k _ => he1 k) (not_lt.1 hsup)
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [hQ, w168018]; exact hP), hQ, w168018]

private theorem w589500 {G : Type} [Field G] {w : Valuation G ℝ≥0} {R : Subring G} {t : G} (ht : w t < 1) (w846707 : t ≠ 0)
    (hint : ∀ r ∈ R, w r ≤ 1) (w424931 : ∀ r ∈ R, w r = 1 ∨ ∃ r' ∈ R, r = t * r') {r : G} (hr : r ∈ R)
    (h0 : r ≠ 0) : ∃ m : ℕ, ∃ u ∈ R, w u = 1 ∧ r = t ^ m * u := by
  have hpos : 0 < w t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 w846707)
  suffices H : ∀ n : ℕ, ∀ r ∈ R, w t ^ n ≤ w r → ∃ m : ℕ, ∃ u ∈ R, w u = 1 ∧ r = t ^ m * u by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0)) ht
    exact H n r hr hn.le
  intro n
  induction n with
  | zero => exact fun r hr h => ⟨0, r, hr, le_antisymm (hint r hr) (by simpa using h), by simp⟩
  | succ n ih =>
    intro r hr h
    rcases w424931 r hr with h1 | ⟨r', hr', rfl⟩
    · exact ⟨0, _, hr, h1, by simp⟩
    · obtain ⟨m, u, hu, hu1, rfl⟩ := ih r' hr' (by
        rw [map_mul, pow_succ'] at h; exact le_of_mul_le_mul_left h hpos)
      exact ⟨m + 1, u, hu, hu1, by ring⟩

private theorem w649057 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) {a : F →ₐ[w687479] Ω}
    {b : E →ₐ[w687479] Ω} {K₁ : Subfield F} {K₂ : Subfield E} {π : w687479} (h₁ : algebraMap w687479 F π ∈ K₁)
    (h₂ : algebraMap w687479 E π ∈ K₂) (hπ : s.v π < 1) {z : Ω} (hz : z ∈ Subring.closure (a '' K₁ ∪ b '' K₂)) :
    ∃ N : ℕ, algebraMap w687479 Ω π ^ N * z ∈ Subring.closure (w396976 w a b K₁ K₂) := by
  have hP : algebraMap w687479 Ω π ∈ Subring.closure (w396976 w a b K₁ K₂) :=
    Subring.subset_closure (Or.inl ⟨_, ⟨h₁, by rw [AlgHom.commutes, hw.1]; exact hπ.le⟩, AlgHom.commutes _ _⟩)
  have key : ∀ t : Ω, ∃ N : ℕ, s.v π ^ N * w t ≤ 1 := fun t => by
    rcases eq_or_ne (w t) 0 with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 h)) hπ
      exact ⟨N, (mul_le_mul_of_nonneg_right hN.le zero_le).trans (inv_mul_cancel₀ h).le⟩
  induction hz using Subring.closure_induction with
  | mem t ht =>
    rcases ht with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨N, hN⟩ := key (a x)
      refine ⟨N, Subring.subset_closure (Or.inl ⟨algebraMap w687479 F π ^ N * x, ⟨mul_mem (pow_mem h₁ N) hx, ?_⟩, ?_⟩)⟩
      · rw [map_mul, map_pow, AlgHom.commutes, map_mul, map_pow, hw.1]; exact hN
      · rw [map_mul, map_pow, AlgHom.commutes]
    · obtain ⟨N, hN⟩ := key (b y)
      refine ⟨N, Subring.subset_closure (Or.inr ⟨algebraMap w687479 E π ^ N * y, ⟨mul_mem (pow_mem h₂ N) hy, ?_⟩, ?_⟩)⟩
      · rw [map_mul, map_pow, AlgHom.commutes, map_mul, map_pow, hw.1]; exact hN
      · rw [map_mul, map_pow, AlgHom.commutes]
  | zero => exact ⟨0, by simp [zero_mem]⟩
  | one => exact ⟨0, by simp⟩
  | add t t' _ _ ih ih' =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := ih'
    refine ⟨N + M, ?_⟩
    have : algebraMap w687479 Ω π ^ (N + M) * (t + t') = algebraMap w687479 Ω π ^ M * (algebraMap w687479 Ω π ^ N * t) +
        algebraMap w687479 Ω π ^ N * (algebraMap w687479 Ω π ^ M * t') := by ring
    rw [this]; exact add_mem (mul_mem (pow_mem hP _) hN) (mul_mem (pow_mem hP _) hM)
  | neg t _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, by rw [mul_neg]; exact neg_mem hN⟩
  | mul t t' _ _ ih ih' =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := ih'
    refine ⟨N + M, ?_⟩
    have : algebraMap w687479 Ω π ^ (N + M) * (t * t') =
        (algebraMap w687479 Ω π ^ N * t) * (algebraMap w687479 Ω π ^ M * t') := by ring
    rw [this]; exact mul_mem hN hM

private theorem w601936 {s : w267866} {w : Valuation Ω ℝ≥0} (hw : v767183 s w) {a : F →ₐ[w687479] Ω}
    {b : E →ₐ[w687479] Ω} (w559697 : v810589 s w a b) {L : Subfield w687479} (hL : w223414 s L) {K₁ : Subfield F}
    {K₂ : Subfield E} {π π₂ : w687479} (hπ : π ∈ L) (h₁ : ∀ c ∈ L, algebraMap w687479 F c ∈ K₁)
    (h₂ : ∀ c ∈ L, algebraMap w687479 E c ∈ K₂) (hl₁ : w302273 s (w578634 w a) K₁ π)
    (hl₂ : w302273 s (w578634 w b) K₂ π₂) {x : Ω} (hx : x ∈ Subfield.closure (a '' K₁ ∪ b '' K₂)) (hx0 : x ≠ 0) :
    ∃ u ∈ Subring.closure (w396976 w a b K₁ K₂), ∃ u' ∈ Subring.closure (w396976 w a b K₁ K₂),
      ∃ c : w687479, w u' = 1 ∧ algebraMap w687479 E c ∈ K₂ ∧ x * u' = u * algebraMap w687479 Ω c ∧
        w x = w (b (algebraMap w687479 E c)) := by
  obtain ⟨z, hz, z', hz', rfl⟩ := Subfield.mem_closure_iff.1 hx
  have w333658 : z ≠ 0 := fun h => hx0 (by simp [h])
  have w646018 : z' ≠ 0 := fun h => hx0 (by simp [h])
  have hP0 : algebraMap w687479 Ω π ≠ 0 := (map_ne_zero _).2 hl₁.2.1
  have w424931 : ∀ r ∈ Subring.closure (w396976 w a b K₁ K₂), w r = 1 ∨
      ∃ r' ∈ Subring.closure (w396976 w a b K₁ K₂), r = algebraMap w687479 Ω π₂ * r' := fun r hr => by
    obtain ⟨ι, _, x, y, hx, hy, rfl⟩ := w166609 hr
    exact w827283 hw w559697 hL hπ h₁ h₂ hl₁ hl₂ x y hx hy
  have ht : w (algebraMap w687479 Ω π₂) < 1 := by rw [hw.1]; exact hl₂.2.2.1
  have w846707 : algebraMap w687479 Ω π₂ ≠ 0 := (map_ne_zero _).2 hl₂.2.1
  obtain ⟨N, hN⟩ := w649057 hw hl₁.1 (h₂ π hπ) hl₁.2.2.1 hz
  obtain ⟨M, hM⟩ := w649057 hw hl₁.1 (h₂ π hπ) hl₁.2.2.1 hz'
  obtain ⟨m, u, hu, hu1, he⟩ := w589500 ht w846707 (fun r hr => w439618 hr) w424931 hN
    (mul_ne_zero (pow_ne_zero _ hP0) w333658)
  obtain ⟨m', u', hu', w826580, w681963⟩ := w589500 ht w846707 (fun r hr => w439618 hr) w424931 hM
    (mul_ne_zero (pow_ne_zero _ hP0) w646018)
  have w343311 : u' ≠ 0 := fun h => by simp [h] at w826580
  have heq : z / z' * u' = u * algebraMap w687479 Ω (π₂ ^ m * π ^ M / (π₂ ^ m' * π ^ N)) := by
    simp only [map_div₀, map_mul, map_pow]
    field_simp
    linear_combination (u' * algebraMap w687479 Ω π₂ ^ m') * he - (u * algebraMap w687479 Ω π₂ ^ m) * w681963
  refine ⟨u, hu, u', hu', π₂ ^ m * π ^ M / (π₂ ^ m' * π ^ N), w826580, ?_, heq, ?_⟩
  · simp only [map_div₀, map_mul, map_pow]
    exact div_mem (mul_mem (pow_mem hl₂.1 _) (pow_mem (h₂ π hπ) _))
      (mul_mem (pow_mem hl₂.1 _) (pow_mem (h₂ π hπ) _))
  · have := congrArg w heq
    rwa [map_mul, map_mul, w826580, hu1, mul_one, one_mul, ← b.commutes] at this

end w037547

public theorem w201529 : w939405 := by
  intro _ F E Ω _ _ _ _ _ _ a b s w hw L K₁ K₂ π π₂ w559697 hL hπ h₁ h₂ hl₁ hl₂
  refine ⟨⟨?_, hl₂.2.1, hl₂.2.2.1, fun x hx hx0 => ?_⟩, fun x hx hx1 => ?_⟩
  · rw [← b.commutes]; exact Subfield.subset_closure (Or.inr ⟨_, hl₂.1, rfl⟩)
  · obtain ⟨u, -, u', -, c, w826580, w982931, heq, w107972⟩ :=
      w037547.w601936 hw w559697 hL hπ h₁ h₂ hl₁ hl₂ hx hx0
    have hc0 : algebraMap w687479 E c ≠ 0 := by
      intro h; apply hx0; rw [← Valuation.zero_iff w, w107972, h, map_zero, map_zero]
    rw [w107972]; exact hl₂.2.2.2 _ w982931 hc0
  · by_cases hx0 : x = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp, by simp [hx0]⟩
    obtain ⟨u, hu, u', hu', c, w826580, w982931, heq, w107972⟩ :=
      w037547.w601936 hw w559697 hL hπ h₁ h₂ hl₁ hl₂ hx hx0
    refine ⟨u * b (algebraMap w687479 E c), mul_mem hu (Subring.subset_closure (Or.inr ⟨_, ⟨w982931, w107972 ▸ hx1⟩, rfl⟩)),
      u', hu', w826580, ?_⟩
    rw [heq, b.commutes]

end w439130.w611278.w561494
