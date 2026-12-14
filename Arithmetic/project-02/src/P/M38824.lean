import P.M19701
import P.M88217
import P.M15230
import P.M86172

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open w057440 (v714870)

namespace v405171

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} {M : w289150 Ω F S}
  {P : Finset S.w931005} {t : Ω} {b : w267866 L t} {ε : F} {β : S.w931005} {V : ValuationSubring F}

theorem w070848 (hM : w690427 b.1 M) (hP : P ⊆ S.v259673) (hε : ε = 1 ∨ ε = -1) (β : S.w931005) :
    M.v β.1 (v714870 M P ε β) = 1 := by
  unfold v714870
  split_ifs with h
  exacts [v156845.w598172 hM (v156845.w774709 hP h) hε, map_one _]

theorem w182149 (hM : w690427 b.1 M) (β : S.w931005) : M.v β.1 (w351761 M P β) = 1 := by
  unfold w351761
  split_ifs
  exacts [v156845.w114336 hM β, map_one _]

theorem w461785 (hM : w690427 b.1 M) (β : S.w931005) : w351761 M P β ≠ 0 := fun h => by simpa [h] using w182149 (P := P) hM β

theorem w209783 (hM : w690427 b.1 M) (hε : ε = 1 ∨ ε = -1) (h : w588642 M P β V) : v714870 M P ε β / w351761 M P β ∈ V := by
  have h0 := w461785 (P := P) hM β
  have h1 := h.2
  simp only [v714870, w351761, v156845.w011686] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (v156845.w370767 M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem v643380 : 0 ∈ M.v129527 β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : w030724 Ω F]

theorem w045661 (k : w032377) (a : F) : {x : w877358 Ω F | ¬x.v494659 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.w482450.w907986 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem w982512 (k : w032377) (hM : w690427 b.1 M) (h : w588642 M P β V) :
    V.valuation (w351761 M P β) ≤ max (V.valuation (v714870 M P 1 β)) (V.valuation (v714870 M P (-1) β)) := by
  have := hF.w734117
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.w133803 k.w482450.w041664 _,
      (hM.ext _ _).trans_le (b.v179990 _), (hM.ext _ _).trans_le (b.v179990 _)⟩
  have e : w351761 M P β = 2⁻¹ * (v714870 M P 1 β + v714870 M P (-1) β) := by
    unfold w351761 v714870
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem v908891 (o : v119115) (hB : v696127 L t) (hM : w690427 b.1 M) (G : S.w931005 → F) (k : S.w931005 → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → w076709 M (fun β => G β * v714870 M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < w246623 M (fun β => G β * v714870 M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ w210261 M fun β => G β * v714870 M P ε β ^ k β) ∧
      ∀ β V, w588642 M P β V → J.sup V.valuation = V.valuation (G β * w351761 M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.w911203 (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (v714870 M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (v759039 V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((v759039 V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (v759039 V (w461785 hM β)).2 (w209783 (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (w982512 o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem w233169 (o : v119115) (hB : v696127 L t) (hM : w690427 b.1 M) (hP : P ⊆ S.v259673) {G : S.w931005 → F} {k : S.w931005 → ℕ}
    (hR : w111917 M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.w931005 → F) (a : F) (h1 : ∀ β, h (S.w224517 β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : w877358 Ω F | ¬x.v494659 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, w588642 M P β V → (φ - h β) / (G β * w351761 M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.w911203 (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (v714870 M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [w070848 hM hP hε]) (w336682.w972931 g1 β))
  obtain ⟨φ, hφ⟩ := o.w265582.w233169 L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using v643380) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (w209783 hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end v405171

theorem w134016 : w676170 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(v405171.v908891 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    v405171.w233169 o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.w460929, or_comm]) (fun β => ?_)
      ((v405171.w045661 o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.w224517 β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end w439130.w893729.v024315.w386538
