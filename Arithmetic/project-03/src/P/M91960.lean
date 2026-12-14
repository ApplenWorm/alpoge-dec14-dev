module
public import P.M53833
public import P.M26522
public import P.M85469

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open IntermediateField

private theorem w491980 {Φ : Type} [Field Φ] [Algebra w687479 Φ] {B : Set Φ} {y : Φ} (hy : y ∈ adjoin w687479 B) :
    ∃ C : Finset w687479, y ∈ Subfield.closure (B ∪ algebraMap w687479 Φ '' C) := by
  classical
  have l : ∀ {C D : Finset w687479}, C ⊆ D → Subfield.closure (B ∪ algebraMap w687479 Φ '' C) ≤
      Subfield.closure (B ∪ algebraMap w687479 Φ '' D) := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))
  induction hy using adjoin_induction with
  | mem x h => exact ⟨∅, Subfield.subset_closure (.inl h)⟩
  | algebraMap c => exact ⟨{c}, Subfield.subset_closure (.inr ⟨c, by simp, rfl⟩)⟩
  | add _ _ _ _ p q => exact p.elim fun C p => q.elim fun D q =>
      ⟨C ∪ D, add_mem (l Finset.subset_union_left p) (l Finset.subset_union_right q)⟩
  | inv _ _ p => exact p.imp fun _ => inv_mem
  | mul _ _ _ _ p q => exact p.elim fun C p => q.elim fun D q =>
      ⟨C ∪ D, mul_mem (l Finset.subset_union_left p) (l Finset.subset_union_right q)⟩

public theorem w140333 : w341764 := by
  classical
  intro K₀ hP hT hC hL hV hN F _ _ G s g φ x v v' inv fin ⟨T, c⟩ ⟨T', c'⟩
  obtain ⟨S, top, hφ, hx⟩ : ∃ S : Finset F, adjoin w687479 (S : Set F) = ⊤ ∧ φ ∈ S ∧ ∀ i, x i ∈ S := by
    have := inv.1.2
    obtain ⟨y, hy⟩ := Field.exists_primitive_element (adjoin w687479 (Set.range x)) F
    refine ⟨insert φ (insert y (Finset.univ.image x)), eq_top_iff.2 ?_, by simp, by simp⟩
    rw [← restrictScalars_top (K := w687479) (F := adjoin w687479 (Set.range x)), ← hy, adjoin_adjoin_left]
    exact adjoin.mono _ _ _ (by rintro _ (⟨i, rfl⟩ | rfl) <;> simp)
  obtain ⟨Φ, _, _, i₁, i₂, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨d, gen⟩ := ((hP F F).2 Φ i₁ i₂).2.1.1 p
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ d
  have w941395 : adjoin w687479 (i₁ '' S ∪ i₂ '' S) = ⊤ := by
    rw [adjoin_union, ← adjoin_map, ← adjoin_map, top, ← gen, adjoin_union, ← AlgHom.fieldRange_eq_map,
      ← AlgHom.fieldRange_eq_map, ← AlgHom.coe_fieldRange, ← AlgHom.coe_fieldRange, adjoin_self, adjoin_self]
  choose C hC' using fun y => w491980 (show μ y ∈ _ from w941395 ▸ mem_top)
  obtain ⟨L, π, full, hπ, sub, l₁, l₂⟩ := hV F s v v' S (S.biUnion C) c.place c'.place
  set K := Subfield.closure ((S : Set F) ∪ algebraMap w687479 F '' L) with hK
  have hS : (S : Set F) ⊆ K := fun y h => Subfield.subset_closure (.inl h)
  have hL' : ∀ c ∈ L, algebraMap w687479 F c ∈ K := fun c h => Subfield.subset_closure (.inr ⟨c, h, rfl⟩)
  have w994966 : ∀ {u : Valuation F ℝ≥0} {T : Fin g → F}, w167902 s u T → ∃ t, w596148 s u (v489398 w687479 φ x) t :=
    fun h => (((K₀.w625828 w687479 F g _).2.2 h.frame.basis).1 _).exists.elim fun ψ e =>
      ⟨_, h.place, _, ψ, h.frame, e, rfl⟩
  choose! N norm using fun (u : Valuation F ℝ≥0) (h : ∃ t, w596148 s u (v489398 w687479 φ x) t) => h
  refine ⟨{u | (∃ t, w596148 s u (v489398 w687479 φ x) t) ∧ w302273 s u K π}, N, ⟨w994966 c, l₁⟩, ⟨w994966 c', l₂⟩,
    fun y hy => norm y hy.1, ?_, fun Ψ _ _ a b e q he w hw f ha hb => ⟨?_, ?_⟩⟩
  · have pos : 0 < s.v π := pos_iff_ne_zero.2 ((map_ne_zero s.v).2 l₁.2.1)
    have w857491 : ∀ u, (∃ t, w596148 s u (v489398 w687479 φ x) t) ∧ w302273 s u K π → ∃ n : ℤ, N u = s.v π ^ n := fun u hu =>
      hN F s u g φ x L K π _ full hπ hL' hu.2 (eq_top_iff.2 (top ▸ adjoin.mono _ _ _ hS)) (hS hφ) (fun i => hS (hx i))
        inv.1 inv.2.1 (norm u hu.1)
    obtain ⟨n, ⟨z, hz, e⟩, min⟩ := Int.exists_least_of_bdd (P := fun n => ∃ u,
      ((∃ t, w596148 s u (v489398 w687479 φ x) t) ∧ w302273 s u K π) ∧ N u = s.v π ^ n) (by
        lift w922246 s φ x to ℝ≥0 using fin.ne with B hB
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ pos).2 l₁.2.2.1)
        refine ⟨-k, fun n ⟨u, hu, e⟩ => (zpow_le_zpow_iff_right_of_lt_one₀ pos l₁.2.2.1).1 ?_⟩
        rw [← e, zpow_neg, zpow_natCast, ← inv_pow]
        exact (ENNReal.coe_le_coe.1 ((w951813 (norm u hu.1)).trans hB.ge)).trans hk.le)
      ((w857491 v ⟨w994966 c, l₁⟩).imp fun n e => ⟨v, ⟨w994966 c, l₁⟩, e⟩)
    refine ⟨z, hz, fun y hy => ?_⟩
    obtain ⟨m, e'⟩ := w857491 y hy
    rw [e, e']
    exact (zpow_le_zpow_iff_right_of_lt_one₀ pos l₁.2.2.1).2 (min m ⟨y, hy, e'⟩)
  · obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Ψ a b (AlgHom.id _ _) inv.1 q
    rw [G.injective _ e (e'.trans he.symm)] at p'
    exact (hC F Ψ a b e s w g φ x _ _ q p' inv.1 inv.2.1 (inv.2.2 Ψ a b e q he) hw f (norm _ ha.1) (norm _ hb.1)).imp
      fun _ h => h.1
  · obtain ⟨l, rfl, rfl⟩ := ((hP F F).2 Ψ a b).2.2 Φ i₁ i₂ p (((hP F F).2 Ψ a b).2.1.1 q).1
    obtain rfl : l.comp μ = e := G.injective _ _ (by rw [he, ← G.map_pt, ← G.map_pt, ← G.map_pt, hμ, map_add])
    have lv := (hL F F Ψ _ _ s w (w779133 hw) L K K π π f full hπ hL' hL' ha.2 hb.2).1
    generalize hK' : Subfield.closure (l.comp i₁ '' K ∪ l.comp i₂ '' K) = K' at lv
    have w220534 : ∀ c ∈ L, algebraMap w687479 Ψ c ∈ K' := fun c h =>
      hK' ▸ Subfield.subset_closure (.inl ⟨_, hL' c h, AlgHom.commutes _ c⟩)
    have le : K ≤ K'.comap (l.comp μ : F →+* Ψ) := Subfield.closure_le.2 (by
      rintro y (h | ⟨c, h, rfl⟩)
      · refine (Subfield.closure_le (t := K'.comap (l : Φ →+* Ψ))).2 ?_ (hC' y)
        rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨c, hc, rfl⟩)
        · exact hK' ▸ Subfield.subset_closure (.inl ⟨z, hS hz, rfl⟩)
        · exact hK' ▸ Subfield.subset_closure (.inr ⟨z, hS hz, rfl⟩)
        · exact show l _ ∈ K' from l.commutes c ▸ w220534 c (sub (Finset.mem_biUnion.2 ⟨y, h, hc⟩))
      · exact show l.comp μ _ ∈ K' from (l.comp μ).commutes c ▸ w220534 c h)
    exact ⟨hL' π hπ, lv.2.1, lv.2.2.1, fun y hy y₀ => lv.2.2.2 _ (le hy) (by simpa using y₀)⟩

end w439130.w611278.w561494
