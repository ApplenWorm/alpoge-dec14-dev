import P.M76444

noncomputable section

namespace w439130.w893729.v425721.w327129

open IntermediateField Polynomial
open scoped NNReal Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]

structure w442380 (v : Valuation K ℝ≥0) (L : IntermediateField K E) (f : E → ℝ≥0) : Prop where
  base : ∀ a, f (algebraMap K E a) = v a
  mul : ∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y
  add : ∀ x ∈ L, ∀ y ∈ L, f (x + y) ≤ max (f x) (f y)

def w442380.v097234 {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0}
    (h : w442380 v L f) : Valuation L ℝ≥0 where
  toFun x := f x
  map_zero' := by simpa using h.base 0
  map_one' := by simpa using h.base 1
  map_mul' x y := h.mul _ x.2 _ y.2
  map_add_le_max' x y := h.add _ x.2 _ y.2

def w946033 {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)
    (x : E) : ℝ≥0 :=
  if h : x ∈ A then w ⟨x, h⟩ else 0

section Spread

variable {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)

theorem w143673 {x : E} (h : x ∈ A) : w946033 A w x = w ⟨x, h⟩ := by
  simp [w946033, h]

theorem w029758 : ∀ x ∈ A, ∀ y ∈ A, w946033 A w (x * y) = w946033 A w x * w946033 A w y := by
  intro x hx y hy
  rw [w143673 A w (A.mul_mem hx hy), w143673 A w hx, w143673 A w hy, ← map_mul]
  rfl

theorem w191072 : ∀ x ∈ A, ∀ y ∈ A, w946033 A w (x + y) ≤ max (w946033 A w x) (w946033 A w y) := by
  intro x hx y hy
  rw [w143673 A w (A.add_mem hx hy), w143673 A w hx, w143673 A w hy]
  exact w.map_add ⟨x, hx⟩ ⟨y, hy⟩

end Spread

variable (ev : w439130.w902588.w984841.w682758) (dl : w439130.w893729.Val.w801910)
  (pl : w439130.w893729.Val.w787180)

include ev in
theorem v317341 (v : Valuation K ℝ≥0) : ∃ f : E → ℝ≥0, w442380 v ⊥ f := by
  have : Algebra.IsAlgebraic K (⊥ : IntermediateField K E) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨w, hw⟩ := ev K (⊥ : IntermediateField K E) v
  refine ⟨w946033 ⊥ w, ⟨fun a => ?_, w029758 ⊥ w, w191072 ⊥ w⟩⟩
  rw [w143673 ⊥ w (IntermediateField.algebraMap_mem _ a), ← hw a]
  rfl

include ev dl pl in
theorem v791119 {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0} (h : w442380 v L f)
    (x : E) : ∃ (M : IntermediateField K E) (g : E → ℝ≥0),
      w442380 v M g ∧ L ≤ M ∧ (∀ y ∈ L, g y = f y) ∧ x ∈ M := by
  let A : IntermediateField L E := adjoin L {x}
  obtain ⟨w, hw⟩ : ∃ w : Valuation A ℝ≥0, ∀ a : L, w (algebraMap L A a) = h.v097234 a := by
    by_cases hx : IsAlgebraic L x
    · have := isAlgebraic_adjoin_simple hx.isIntegral
      exact ev L A h.v097234
    · have ht : Transcendental L (AdjoinSimple.gen L x) :=
        (transcendental_algebraMap_iff (a := AdjoinSimple.gen L x) (algebraMap A E).injective).mp hx
      have htop : ∀ z : A, z ∈ adjoin L {AdjoinSimple.gen L x} := by
        intro z
        have hle : A ≤ (adjoin L {AdjoinSimple.gen L x}).map A.val :=
          adjoin_simple_le_iff.mpr
            ((IntermediateField.mem_map _).mpr ⟨_, mem_adjoin_simple_self _ _, rfl⟩)
        obtain ⟨z', hz', w808970⟩ := (IntermediateField.mem_map _).mp (hle z.2)
        rwa [show z' = z from Subtype.ext w808970] at hz'
      have halg : Algebra.IsAlgebraic (adjoin L {AdjoinSimple.gen L x}) A :=
        ⟨fun z => isAlgebraic_algebraMap (R := adjoin L {AdjoinSimple.gen L x}) (A := A) ⟨z, htop z⟩⟩
      obtain ⟨w, hd⟩ := (dl L A h.v097234 (AdjoinSimple.gen L x) 0).1 1 one_pos ht halg
      refine ⟨w, fun a => ?_⟩
      have hc := hd (C a)
      rw [aeval_C, (pl L h.v097234 0 1 one_pos).const a] at hc
      exact_mod_cast hc
  have w569935 : ∀ y ∈ L, y ∈ A := fun y hy => by
    have := A.algebraMap_mem (⟨y, hy⟩ : L)
    exact this
  have hcomp : ∀ y ∈ L, w946033 A w y = f y := by
    intro y hy
    rw [w143673 A w (w569935 y hy)]
    have e1 : (⟨y, w569935 y hy⟩ : A) = algebraMap L A ⟨y, hy⟩ := Subtype.ext rfl
    rw [e1, hw ⟨y, hy⟩]
    rfl
  refine ⟨A.restrictScalars K, w946033 A w, ⟨fun a => ?_, fun y hy z hz => ?_, fun y hy z hz => ?_⟩,
    fun y hy => (mem_restrictScalars K).mpr (w569935 y hy), hcomp,
    (mem_restrictScalars K).mpr (mem_adjoin_simple_self _ _)⟩
  · rw [hcomp _ (L.algebraMap_mem a), h.base a]
  · exact w029758 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)
  · exact w191072 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)

abbrev w558414 (v : Valuation K ℝ≥0) : Type :=
  {p : IntermediateField K E × (E → ℝ≥0) // w442380 v p.1 p.2}

def w098372 {v : Valuation K ℝ≥0} (p q : w558414 (E := E) v) : Prop :=
  p.1.1 ≤ q.1.1 ∧ ∀ y ∈ p.1.1, q.1.2 y = p.1.2 y

theorem w755503 {v : Valuation K ℝ≥0} {p q s : w558414 (E := E) v} (hpq : w098372 p q)
    (hqs : w098372 q s) : w098372 p s :=
  ⟨hpq.1.trans hqs.1, fun y hy => (hqs.2 y (hpq.1 hy)).trans (hpq.2 y hy)⟩

theorem w185568 {v : Valuation K ℝ≥0} (c : Set (w558414 (E := E) v)) (hc : IsChain w098372 c)
    (p₀ : w558414 v) (hp₀ : p₀ ∈ c) : ∃ ub, ∀ a ∈ c, w098372 a ub := by
  have common : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, w098372 p s ∧ w098372 q s := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | w713276
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => rfl⟩⟩
    rcases hc hp hq w713276 with h | h
    · exact ⟨q, hq, h, ⟨le_rfl, fun _ _ => rfl⟩⟩
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, h⟩
  have agree : ∀ p ∈ c, ∀ q ∈ c, ∀ y ∈ p.1.1, y ∈ q.1.1 → p.1.2 y = q.1.2 y := by
    intro p hp q hq y hyp w415551
    obtain ⟨s, -, hps, hqs⟩ := common p hp q hq
    rw [← hps.2 y hyp, hqs.2 y w415551]
  let t : c → IntermediateField K E := fun p => p.1.1.1
  have dir : Directed (· ≤ ·) t := by
    intro i j
    obtain ⟨s, hs, his, hjs⟩ := common i.1 i.2 j.1 j.2
    exact ⟨⟨s, hs⟩, his.1, hjs.1⟩
  have : Nonempty c := ⟨⟨p₀, hp₀⟩⟩
  have memU : ∀ y, y ∈ iSup t ↔ ∃ p ∈ c, y ∈ p.1.1 := by
    intro y
    rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨p, hp, hy⟩ => ⟨⟨p, hp⟩, hy⟩⟩
  let fU : E → ℝ≥0 := fun y => if h : ∃ p ∈ c, y ∈ p.1.1 then h.choose.1.2 y else 0
  have key : ∀ p ∈ c, ∀ y ∈ p.1.1, fU y = p.1.2 y := by
    intro p hp y hy
    have h : ∃ p ∈ c, y ∈ p.1.1 := ⟨p, hp, hy⟩
    simp only [fU, h, dite_true]
    exact agree _ h.choose_spec.1 p hp y h.choose_spec.2 hy
  have both : ∀ x ∈ iSup t, ∀ y ∈ iSup t, ∃ s ∈ c, x ∈ s.1.1 ∧ y ∈ s.1.1 := by
    intro x hx y hy
    obtain ⟨p, hp, hxp⟩ := (memU x).mp hx
    obtain ⟨q, hq, w415551⟩ := (memU y).mp hy
    obtain ⟨s, hs, hps, hqs⟩ := common p hp q hq
    exact ⟨s, hs, hps.1 hxp, hqs.1 w415551⟩
  have hU : w442380 v (iSup t) fU := by
    refine ⟨fun a => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [key p₀ hp₀ _ (IntermediateField.algebraMap_mem _ a), p₀.2.base a]
    · obtain ⟨s, hs, hxs, w336925⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.mul_mem hxs w336925), key s hs x hxs, key s hs y w336925, s.2.mul x hxs y w336925]
    · obtain ⟨s, hs, hxs, w336925⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.add_mem hxs w336925), key s hs x hxs, key s hs y w336925]
      exact s.2.add x hxs y w336925
  exact ⟨⟨(iSup t, fU), hU⟩, fun a ha => ⟨le_iSup t ⟨a, ha⟩, key a ha⟩⟩

include ev dl pl in
theorem v973109 (v : Valuation K ℝ≥0) : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a := by
  obtain ⟨f₀, h₀⟩ := v317341 (E := E) ev v
  have hb : ∀ c : Set (w558414 (E := E) v), IsChain w098372 c → ∃ ub, ∀ a ∈ c, w098372 a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨(⊥, f₀), h₀⟩, fun a ha => ha.elim⟩
    · exact w185568 c hc p₀ hp₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hb w755503
  have w264725 : ∀ x, x ∈ m.1.1 := by
    intro x
    obtain ⟨M, g, hg, hle, hcomp, hx⟩ := v791119 ev dl pl m.2 x
    exact (hm ⟨(M, g), hg⟩ ⟨hle, hcomp⟩).1 hx
  refine ⟨{ toFun := m.1.2
            map_zero' := by simpa using m.2.base 0
            map_one' := by simpa using m.2.base 1
            map_mul' := fun x y => m.2.mul x (w264725 x) y (w264725 y)
            map_add_le_max' := fun x y => m.2.add x (w264725 x) y (w264725 y) }, fun a => ?_⟩
  exact m.2.base a

end w439130.w893729.v425721.w327129

namespace w439130.w893729.v425721

theorem w285485 : w624382 := by
  intro ev dl pl K E _ _ _ v
  exact w327129.v973109 ev dl pl v

end w439130.w893729.v425721
