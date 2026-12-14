module
public import P.M87205

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

theorem w800039 {f : L} : f ∈ R.W ↔ R.v055553 f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem w533517 (f : L) (hf : f ∈ R.W) : R.v711957 f = R.w422597 ⟨f, hf⟩ := by
  simp [v711957, hf]

private theorem w583744 (a : k) (ha : a ∈ R.w946951) :
    R.w593247 a = R.w978319 ⟨a, ha⟩ := by
  simp [w593247, ha]

theorem w508530 (f : R.W) : R.v711957 f = R.w422597 f :=
  w533517 _ f.2

theorem w162003 {f : L} (hf : f ∉ R.W) : R.v711957 f = 0 := by
  simp [v711957, hf]

theorem w203673 (a : R.w946951) : R.w593247 a = R.w978319 a :=
  w583744 _ a.2

@[simp] theorem w466770 : R.v711957 0 = 0 := by
  rw [w533517 0 (zero_mem _), ← map_zero R.w422597]
  rfl

@[simp] theorem w434179 : R.v711957 1 = 1 := by
  rw [w533517 1 (one_mem _), ← map_one R.w422597]
  rfl

theorem w484795 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.v711957 (f + g) = R.v711957 f + R.v711957 g := by
  rw [w533517 _ (add_mem hf hg), w533517 _ hf, w533517 _ hg, ← map_add]
  rfl

theorem w370020 (f : L) : R.v711957 (-f) = -R.v711957 f := by
  by_cases hf : f ∈ R.W
  · rw [w533517 _ (neg_mem hf), w533517 _ hf, ← map_neg]
    rfl
  · rw [w162003 hf, w162003 (by rwa [neg_mem_iff]), neg_zero]

theorem w423410 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.v711957 (f - g) = R.v711957 f - R.v711957 g := by
  rw [sub_eq_add_neg, w484795 hf (neg_mem hg), w370020, sub_eq_add_neg]

theorem w307955 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.v711957 (f * g) = R.v711957 f * R.v711957 g := by
  rw [w533517 _ (mul_mem hf hg), w533517 _ hf, w533517 _ hg, ← map_mul]
  rfl

theorem w953031 (f : L) (n : ℕ) : R.v711957 (f ^ n) = R.v711957 f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [w533517 _ (pow_mem hf n), w533517 _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have w029106 : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have w462571 : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n w029106),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [w162003 w462571, w162003 hf, zero_pow n.succ_ne_zero]

theorem w540089 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.v711957 (∑ i ∈ s, f i) = ∑ i ∈ s, R.v711957 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w484795 (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem w008382 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.v711957 (∏ i ∈ s, f i) = ∏ i ∈ s, R.v711957 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      w307955 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem v802981 {f : L} (hf : f ∈ R.W) : R.v711957 f = 0 ↔ R.v055553 f < 1 := by
  rw [w533517 _ hf, R.w096785]

theorem w275686 {f : L} : R.v711957 f ≠ 0 ↔ R.v055553 f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, v802981 hf, not_lt]
    exact ⟨fun h => le_antisymm (w800039.1 hf) h, fun h => h.ge⟩
  · rw [w162003 hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (w800039.2 h.le) hf⟩

private theorem w683235 {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.v711957 f = 0 := by
  by_contra h
  have h1 := w275686.1 h
  exact hinv (w800039.2 (by rw [map_inv₀, h1, inv_one]))

theorem w842133 (f : L) : R.v711957 f⁻¹ = (R.v711957 f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← w307955 hf hinv, mul_inv_cancel₀ h0, w434179]
    · rw [w162003 hinv, w683235 hinv, inv_zero]
  · rw [w162003 hf, inv_zero,
      w683235 (f := f⁻¹) (by rwa [inv_inv])]

theorem w690201 {f g : L} (hf : f ∈ R.W) (hg : R.v055553 g = 1) :
    f / g ∈ R.W ∧ R.v711957 (f / g) = R.v711957 f / R.v711957 g := by
  have hinv : g⁻¹ ∈ R.W := w800039.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, w307955 hf hinv, w842133, div_eq_mul_inv]

theorem w337694 (b : w084172) : ∃ f ∈ R.W, R.v711957 f = b := by
  obtain ⟨f, rfl⟩ := R.w103644 b
  exact ⟨f, f.2, w508530 f⟩

theorem w427117 (b : w091031) : ∃ a ∈ R.w946951, R.w593247 a = b := by
  obtain ⟨a, rfl⟩ := R.w465100 b
  exact ⟨a, a.2, w203673 a⟩

theorem w976139 (a : k) :
    R.v711957 (algebraMap k L a) = algebraMap w091031 w084172 (R.w593247 a) := by
  by_cases ha : a ∈ R.w946951
  · rw [w533517 _ ha, w583744 _ ha]
    exact R.w078830 ⟨a, ha⟩
  · rw [w162003 ha]
    simp [w593247, ha]

theorem w990298 {a : k} (ha : a ∈ R.w946951) :
    R.w593247 a = 0 ↔ R.v055553 (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap w091031 w084172).injective, ← w976139,
    v802981 ha]

theorem w544606 {a : k} {f : L} (ha : a ∈ R.w946951) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.v711957 (a • f) = R.w593247 a • R.v711957 f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [w307955 ha hf, w976139]⟩

private def w312637 (R : v760493 k L w091031 w084172) : R.w946951 →+* R.W :=
  (algebraMap k L).restrict R.w946951 R.W fun _ ha => ha

private theorem w245059 :
    R.w422597.comp (w312637 R) = (algebraMap w091031 w084172).comp R.w978319 :=
  RingHom.ext fun a => R.w078830 a

private theorem w632158 {x : L} (hx : x ∈ R.W) (p : R.w946951[X]) :
    aeval x p = ((p.eval₂ (w312637 R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem w273402 {x : L} (hx : x ∈ R.W) (p : R.w946951[X]) :
    R.w422597 (p.eval₂ (w312637 R) ⟨x, hx⟩) = aeval (R.v711957 x) (p.map R.w978319) := by
  rw [hom_eval₂, w245059, aeval_def, eval₂_map, w533517 _ hx]

theorem w643550 {x : L} (hx : x ∈ R.W) (p : R.w946951[X]) :
    aeval x p ∈ R.W ∧ R.v711957 (aeval x p) = aeval (R.v711957 x) (p.map R.w978319) := by
  rw [w632158 hx]
  exact ⟨Subtype.prop _, by rw [w508530, w273402]⟩

theorem w296701 {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.w946951[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.v711957 (aevalAeval x y p) =
      aevalAeval (R.v711957 x) (R.v711957 y) (p.map (mapRingHom R.w978319)) := by
  let E : R.w946951[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (w312637 R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.w946951[X][X] →ₐ[R.w946951] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact w632158 hx a
    · simp [E]
  have h2 : R.w422597.comp E = ((aevalAeval (R.v711957 x) (R.v711957 y) :
      w091031[X][X] →ₐ[w091031] w084172) : _ →+* w084172).comp (mapRingHom (mapRingHom R.w978319)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact w273402 hx a
    · simp [E, w533517 _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, w508530]
  exact congrArg (fun φ : _ →+* w084172 => φ p) h2

theorem w812934 {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.w946951) :
    ∃ q : R.w946951[X], q.map (algebraMap R.w946951 k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.w946951 k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem w905055 {E : Submodule k L} {b : w084172} :
    b ∈ R.w389292 E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.v711957 f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [w466770, w162003 hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, w466770⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, w784762, rfl⟩ := hb
    obtain ⟨g, w090448, w198414, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE w090448, add_mem w784762 w198414, w484795 w784762 w198414⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, w784762, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.w427117 c
    exact ⟨a • f, E.smul_mem a hfE, (w544606 ha w784762).1, (w544606 ha w784762).2⟩

theorem w192130 {E : Submodule k L} {E' : Submodule w091031 w084172} :
    R.w389292 E ≤ E' ↔ ∀ f ∈ E, R.v711957 f ∈ E' := by
  rw [w389292, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem w091378 {x : L} (hx : Transcendental w091031 (R.v711957 x)) :
    R.v055553 x = 1 :=
  w275686.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem w188633 {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem w595652.v308409 {x : L} (hx : R.w595652 x) : R.w595652 x⁻¹ := by
  have h1 := w091378 hx.transcendental
  refine ⟨w800039.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [w842133]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [w842133, w188633, w188633]
    exact hx.finrank_eq

theorem w920838.v668769 {K : Type} [Field K] [Algebra K L] (h : R.w920838 K) : R.v407544 := by
  obtain ⟨x, hx⟩ := h.w500693
  exact ⟨⟨_, hx⟩, h.w858492⟩

theorem v407544.w862134 (h : R.v407544) : R.w920838 L := by
  obtain ⟨x, hx⟩ := h.w500693
  refine ⟨⟨x, by simpa using hx⟩, h.w858492, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.w337694 b
  exact subset_adjoin w091031 _ ⟨f, by simpa using hf⟩

end v760493

end w439130.w250134
