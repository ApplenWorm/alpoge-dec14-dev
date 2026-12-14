import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w467530

variable {L : Type} [Field L]

theorem w034935 {S : w753444 L} (hC : w325526) (E : ∀ i, v211053 L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ w169090 L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (w169090 L (E i)) := fun i => hC.w581873 L (S.K i) (E i)
  let f : (∀ i, w169090 L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (w169090 L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end w467530

theorem w467530 : w672904 := by
  intro k w760422 w313416 w498103 hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG w859586
  obtain ⟨-, w087399, w499744, w385111, -, -⟩ := w313416 L Ω F t ht X b S M hM G hG
  have hK : M.tow815563.w032377 b.1 := k.v508934 ht hM
  have hC := k.w482450
  have hMod : w887255 X b.1 M := k.v034729 ht X hM
  have hV := hM.tow398337
  have w240261 : ∀ i, ∃ c : Ω, b.1 c = w422934 M G i := by
    intro i
    have := hC.w807625 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (w877358 L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((w087399 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using w240261
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => w499744 i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have w492318 : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = w422934 M G i := fun i => by rw [hsF, hV.ext, hs]
  have w695915 : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / w422934 M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have w387345 : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have w111912 : ∀ β γ : S.w931005, (γ = β ∨ γ = S.w224517 β) → M.v β.1 (G γ) = w422934 M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((w087399 _).2.2.1).symm
    · have h := (w087399 (S.w224517 β)).2.2.2
      rw [S.w460929] at h
      exact h.symm
  have w672845 : ∀ β γ : S.w931005, (γ = β ∨ γ = S.w224517 β) → w203214 M G β.1 β.2 = -M.v276258 Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (w087399 _).1
    · have h := (w087399 (S.w224517 β)).2.1
      rw [S.w460929] at h
      exact h
  have hu : ∀ β γ : S.w931005, (γ = β ∨ γ = S.w224517 β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, w111912 β γ hγ, hvs, mul_inv_cancel₀ (w499744 _)]
  have w270027 : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.w156057 i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have w472461 : ∀ β γ : S.w931005, (γ = β ∨ γ = S.w224517 β) →
      β.2.v121985 (M.red β.1 (G γ * (sF β.1)⁻¹)) = -w203214 M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [w387345]; exact hu β γ hγ
    rw [w672845 β γ hγ, neg_neg, hK.w697669 β (G γ) _ h1, w387345]
  have w257914 : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.v494659 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ w169090 L (w203214 M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.w807625 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (w877358 L (S.K i))
    refine ⟨?_, (hC.w335429 L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.w574632 i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.v494659 (-w203214 M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (w472461 ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.w058150 hC.w633397 (hf P).2 h2
      rwa [zero_add] at this
  have w417063 : ∀ q ∈ w169090 Ω (w157548 M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ w210261 M G := by
    intro q hq w573381
    refine (w385111 q).mpr ⟨hq, ?_⟩
    unfold w901410
    refine Finset.sup_le fun i _ => ?_
    rw [← w695915]
    exact w573381 i
  let : LinearOrder S.w931005 := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, w132073⟩ : ∃ σ : S.w931005 → S.w931005, (∀ β, σ β = β ∨ σ β = S.w224517 β) ∧
      ∀ β, σ (S.w224517 β) = σ β :=
    ⟨fun β => min β (S.w224517 β), fun β => min_choice _ _, fun β => by
      show min (S.w224517 β) (S.w224517 (S.w224517 β)) = min β (S.w224517 β)
      rw [S.w460929, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.w931005, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.w931005, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, w111912 β _ (hσ β), div_self (w499744 _)]
  have w036682 : ∀ β : S.w931005, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.w574632 β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (w492318 _)]
  have w528902 : ∀ β, γ' β ≠ 0 ∧ β.2.v121985 (γ' β) = w203214 M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := w270027 _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.w926864 hC.w633397 hn, w472461 β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ w169090 L (w203214 M G i)) →
      (∀ β ∈ S.v259673, M.ev β (f β.1 / G (σ β)) = M.ev (S.w224517 β) (f (S.w224517 β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.w993481 1 (w203214 M G) γ' := by
    intro f hf w000881
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.w224517 β).2.val (M.red (S.w224517 β).1 (f (S.w224517 β).1 * (sF (S.w224517 β).1)⁻¹) * γ' (S.w224517 β))
    rw [w036682 β _ (hf β.1).1, w036682 (S.w224517 β) _ (hf _).1, w132073, one_mul]
    exact w000881 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.w993481 1 (w203214 M G) γ') :=
    ⟨_, rfl⟩
  have w383449 : Module.Finite L U := by
    rw [hU]
    exact w467530.w034935 hC (w203214 M G) _ fun q hq => hq.1
  have w833597 : FiniteDimensional Ω (w169090 Ω (w157548 M G)) := hC.w581873 Ω F _
  have hfin : FiniteDimensional Ω (w169090 Ω (X.K - w157548 M G)) := hC.w581873 Ω F _
  have w066773 := k.form.w667579 L S 1 (w203214 M G) γ' T (one_mul 1) (fun β _ => w528902 β) w859586.1 w859586.2.1
    w859586.2.2
  rw [← hU] at w066773
  have w418967 : ∀ q ∈ w169090 Ω (w157548 M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq w573381
    have hms := w417063 q hq w573381
    have w841483 : ∀ β, q / G β ∈ M.v129527 β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => w257914 i q fun P =>
      ⟨(w841483 ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (w841483 ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.v129527 β := by
      rcases hσ β with e | e <;> rw [e]
      · exact w841483 β
      · rw [← M.w873980]
        exact w841483 _
    exact hMod.w901253 (fun c hc => b.v328374 hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (w492318 i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (w169090 Ω (w157548 M G)) U hsne
    inferInstance w383449 w418967
  have w181890 := hC.w263489 Ω F X (w157548 M G)
  have w795580 := (w498103 L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (w203214 M G i).v957260 - S.d i) =
      2 * (w157548 M G).v957260 - (2 * (w236986 Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, w795580]
    rfl
  rw [hsum] at w066773
  have h1 := hR.1
  have hK0 : finrank Ω (w169090 Ω (X.K - w157548 M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (w169090 Ω (w157548 M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh w000881 => ?_⟩
  have w017120 : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ w169090 L (w203214 M G i) :=
    fun i => w257914 i (h i) fun P =>
      (((w760422 L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h w017120 fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact w000881 β hβ
    · have := w000881 (S.w224517 β) (S.w093545.mpr hβ)
      rw [S.w460929] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, w417063 q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.w286203 (hq' i).1 (w017120 i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (w017120 i).1
  have hlt := (hV.w156057 i _ hle).mp hr
  rw [w695915] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (w499744 i))).mp hlt

end w439130.w893729.v084879
