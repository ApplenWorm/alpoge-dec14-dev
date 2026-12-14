import P.M78339

noncomputable section
namespace w439130.v240138.w558538
open w563048.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure v113175 (W : ValuationSubring K) (f : L) where
  d : w037300 W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.v040221 f⟯) V.1.v760515
  c : ∀ V : w037300 W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.v040221 f⟯) V.1.v760515
  b : (Σ V : w037300 W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ w163803 W.toSubring f
  self : ∀ i : (Σ V : w037300 W f, Fin (d V)), i.1.1.v040221 (b i) = c i.1 i.2
  other : ∀ (i : Σ V : w037300 W f, Fin (d V)) (V : w037300 W f), V ≠ i.1 → V.1.v040221 (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w380274)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem w839099 (hf : Transcendental K f) {x : L} (hx : x ∈ w163803 W.toSubring f) : ∀ V ∈ w037300 W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem w288574 (hf : Transcendental K f) : Nonempty (v113175 W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : w037300 W f, FiniteDimensional ((ResidueField W)⟮V.1.v040221 f⟯) V.1.v760515 := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact w275895 (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : w037300 W f => finrank ((ResidueField W)⟮V.1.v040221 f⟯) V.1.v760515
  let c := fun V : w037300 W f => Module.finBasis ((ResidueField W)⟮V.1.v040221 f⟯) V.1.v760515
  choose x hx using fun i : (Σ V : w037300 W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : v005280 L W, V.v760515) i.1.1 (c i.1 i.2))
  choose p hp1 w840784 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : w037300 W f, Fin (d V)), i.1.1.v040221 (aeval f (p i)) ≠ 0 := fun i =>
    v005280.w341591 _ |>.2 (hp1 i _ i.1.2)
  have w554065 : ∀ i : (Σ V : w037300 W f, Fin (d V)), i.1.1.v040221 (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.v040221 f⟯ :=
    fun i => w598905 h hW i.1.2 ((w949280 h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : w037300 W f, Fin (d V) → ((ResidueField W)⟮V.1.v040221 f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, w554065 ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, w840784, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.w574632 hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.w574632 hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem v233583 (hf : Transcendental K f) (Λ : v113175 W f) [Fintype (w037300 W f)]
    {a : (Σ V : w037300 W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (w713276 : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ w037300 W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ w037300 W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, w271445⟩, _, h1⟩ := w405439 h hW hf ha w713276
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => w839099 h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.v040221 f⟯ := fun j =>
    ⟨V.v040221 (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      w391139 h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have w418967 : V.v040221 (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [w503447 _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : w037300 W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.w574632 (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.w574632 (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.w341591.1 fun e => ?_
  rw [w418967] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e w271445
  exact V.w341591.2 (h1 V hV) (congrArg Subtype.val this)

theorem v255836 (hf : Transcendental K f) (Λ : v113175 W f) [Fintype (w037300 W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := v233583 h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem v812463 (hf : Transcendental K f) (Λ : v113175 W f) [Fintype (w037300 W f)]
    {a : (Σ V : w037300 W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ w037300 W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ w037300 W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨w674330, w844658, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := v233583 h hW hf Λ ha ⟨w674330, fun e => hi1 (e ▸ w844658.V.zero_mem)⟩
  have w714283 : t ∉ W := fun w731930 => hi1 (by
    have := w844658.V.mul_mem _ _ (ht w674330 w844658 hV1) ((w509576 w844658 t).2 w731930)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have w344057 : W.valuation t⁻¹ < 1 := (v893886 W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := w629804 V.V (hx V hV) ((w314917 V _).2 w344057)
  rw [h1] at this; exact lt_irrefl _ this

end w439130.v240138.w558538
