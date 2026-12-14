import P.M08255

noncomputable section
namespace w439130.v240138.w558538
open w563048.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem w503447 (V : v005280 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.v040221 (∑ i ∈ s, g i) = ∑ i ∈ s, V.v040221 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.w156057]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.w315292 (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w380274) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem w598905 {V : v005280 L W} (hV : V ∈ w037300 W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.v040221 (aeval f p) ∈ (ResidueField W)⟮V.v040221 f⟯ := by
  have w249025 := w339672 h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((w509576 V _).2 (hp i)) (V.V.pow_mem w249025 i)
  rw [aeval_eq_sum_range, w503447 _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.w574632 ((w509576 V _).2 (hp i)) (V.V.pow_mem w249025 i), V.w297342 w249025]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.w369072]
  exact IntermediateField.algebraMap_mem _ _

theorem w391139 (hf : Transcendental K f) {V : v005280 L W} (hV : V ∈ w037300 W f) {r : L} (hr : r ∈ K⟮f⟯)
    (w433663 : r ∈ V.V) : V.v040221 r ∈ (ResidueField W)⟮V.v040221 f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := w348245 h hW hf hr
  have w371077 := w196479 h hW hf hV hu hu1
  have w338154 := (V.V.valuation_le_one_iff _).1 w371077.le
  have hp : V.v040221 (aeval f p) = V.v040221 r * V.v040221 (aeval f u) := by rw [← e, V.w574632 w433663 w338154]
  have hu0 : V.v040221 (aeval f u) ≠ 0 := V.w341591.2 w371077
  have : V.v040221 r = V.v040221 (aeval f p) / V.v040221 (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (w949280 h hW hV p).1 (e ▸ V.V.mul_mem _ _ w433663 w338154)
  exact div_mem (w598905 h hW hV hpW) (w598905 h hW hV hu)

theorem w772271 {V : v005280 L W} (hV : V ∈ w037300 W f) {μ : V.v760515} (hμ : μ ∈ (ResidueField W)⟮V.v040221 f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.v040221 r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, w339672 h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (w509576 V _).2 w.2, V.w369072 w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, w433663, rfl⟩ := hx
    obtain ⟨s, hs, w127074, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ w433663 w127074, V.w315292 w433663 w127074⟩
  | inv x _ hx =>
    obtain ⟨r, hr, w433663, rfl⟩ := hx
    by_cases h0 : V.v040221 r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.w156057]⟩
    have u := V.w341591.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.w675989 u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, w433663, rfl⟩ := hx
    obtain ⟨s, hs, w127074, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ w433663 w127074, V.w574632 w433663 w127074⟩

theorem w405439 (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (w713276 : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ w037300 W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ w037300 W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨w105420, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => w479701 h hW w105420 (a i)
  obtain ⟨i0, w802658, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) w713276
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have w185802 := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 w802658)
  have w350410 : ∀ i, a i / algebraMap K L (c i0) ∈ w105420.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← w105420.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, w105420.V.valuation_le_one_iff,
      w509576, ← w251261 W (c0 i0 w802658)]
    exact hmax i hi
  have w429480 : w105420.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 w185802)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 w802658, fun i V hV => w718226 h hW hf (hF i) hV0 hV (w350410 i), i0, w802658, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (w718226 h hW hf (hF i0) hV0 hV (w350410 i0)))
    (not_lt.1 fun hl => ?_)
  have := w974112 h hW hf (hF i0) hV hV0 hl
  rw [w429480] at this; exact lt_irrefl _ this

end w439130.v240138.w558538
