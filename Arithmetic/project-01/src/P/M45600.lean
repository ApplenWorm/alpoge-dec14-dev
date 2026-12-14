module
public import P.M95403
public import P.M33784

noncomputable section
namespace w439130.w611278.w561494.w596350
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra w687479 F]

theorem w609229 (K : Subfield F) (hK : adjoin w687479 (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset w687479, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap w687479 F '' C) := by
  classical
  have mono : ∀ {C C' : Finset w687479}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap w687479 F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap w687479 F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset w687479, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap w687479 F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap w687479 F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin w687479 (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def w896732 (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄w687479]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D w687479 F (k i)

section w896732
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem w896732.v665726 : w896732 v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem w896732.v850030 {k : F} (hk : k ∈ K) (w573381 : v k ≤ 1) :
    w896732 v K (KaehlerDifferential.D w687479 F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, w573381⟩, by simp⟩

theorem w896732.add {ω ω' : Ω[F⁄w687479]} (h : w896732 v K ω) (h' : w896732 v K ω') :
    w896732 v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem w896732.smul {ω : Ω[F⁄w687479]} {a : F} (ha : v a ≤ 1) (h : w896732 v K ω) :
    w896732 v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem w896732.v121055 {ω ω' : Ω[F⁄w687479]} (h : w896732 v K ω) (h' : w896732 v K ω') :
    w896732 v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem w154509 {L' : Subfield w687479} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id w687479 F) '' {x ∈ K | v (AlgHom.id w687479 F x) ≤ 1} ∪
      (Algebra.ofId w687479 F) '' {c ∈ L' | v (Algebra.ofId w687479 F c) ≤ 1})) :
    v y ≤ 1 ∧ w896732 v K (KaehlerDifferential.D w687479 F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, w144612⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, w896732.v850030 hxK hxv⟩
    · simp only [Algebra.ofId_apply] at w144612 ⊢
      exact ⟨w144612, by rw [Derivation.map_algebraMap]; exact w896732.v665726⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact w896732.v665726⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact w896732.v665726⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end w896732

theorem w229343 (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem w245065 (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra w713276
  push_neg at w713276
  have := v.map_sum_lt one_ne_zero w713276
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem w925802 {g : ℕ} (φ : F) (x : Fin g → F) : v489398 w687479 φ x = φ • v489398 w687479 1 x := by
  simp [v489398]

theorem w728922 (facts : w872074) (w274997 : w037547) (hA : w277483) (hD : w914115) :
    w596350 := by
  intro F _ _ s v g φ x L K π t hL w193989 hLK w378092 hadj w285175 hxK hx hφ hnorm
  classical
  unfold w302273 at w378092
  obtain ⟨w225198, T, ψ, hT, w365541, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap w687479 F c) = s.v c := w225198.const
  have w667695 : w302273 s s.v L π := by
    refine ⟨w193989, w378092.2.1, w378092.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := w378092.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap w687479 F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => w609229 K hadj (T j)
  obtain ⟨L', π', w734074, w159045, w684102⟩ := hA s L π (Finset.univ.biUnion C) w667695
  have w492371 : v767183 s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := w225198.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have w559697 : v810589 s v (AlgHom.id w687479 F) (Algebra.ofId w687479 F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : w578634 v (AlgHom.id w687479 F) = v := Valuation.ext fun _ => rfl
  have hb : w578634 v (Algebra.ofId w687479 F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, w762077⟩ := w274997 F w687479 F (AlgHom.id w687479 F) (Algebra.ofId w687479 F) s v w492371 L K L' π π' w559697 hL w193989
    hLK (fun c hc => w734074 hc) (by rw [ha]; exact w378092) (by rw [hb]; exact w684102)
  have w477261 : ∀ j, w896732 v K (KaehlerDifferential.D w687479 F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id w687479 F) '' K ∪ (Algebra.ofId w687479 F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, w159045 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, w094685, hpq⟩ := w762077 (T j) hmem (hT.mem j)
    have hp' := w154509 hp
    have hq' := w154509 hq
    have w190203 : q ≠ 0 := fun h => by simp [h] at w094685
    have hD : KaehlerDifferential.D w687479 F (T j) =
        q⁻¹ • (KaehlerDifferential.D w687479 F p - T j • KaehlerDifferential.D w687479 F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ w190203, one_smul]
    rw [hD]
    exact (hp'.2.v121055 (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, w094685, inv_one])
  choose n c k hc hk w432260 using w477261
  have w354342 : v489398 w687479 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • v489398 w687479 1 (fun j => k j (r j)) := by
    simp only [v489398, one_smul]
    rw [show (fun i => KaehlerDifferential.D w687479 F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D w687479 F (k i m) from funext w432260]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄w687479])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D w687479 F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄w687479])).toMultilinearMap.map_smul_univ _ _
  have w083319 : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      v489398 w687479 1 (fun j => k j (r j)) = J • v489398 w687479 1 T := by
    intro r
    choose a ha w838079 using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, w229343 v _ fun i j => ha i j, ?_⟩
    rw [(facts.w625828 w687479 F g T).1 1 _ (Matrix.of a) w838079, one_mul, w925802]
  choose J w353089 w513829 using w083319
  have h1 : v489398 w687479 1 T ≠ 0 := (facts.w625828 w687479 F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : v489398 w687479 1 T = (∑ r, (∏ j, c j (r j)) * J r) • v489398 w687479 1 T := by
      conv_lhs => rw [w354342]
      simp only [w513829, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • v489398 w687479 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := w245065 v Finset.univ _ hsum
  have w495434 : v (J r) = 1 := by
    refine le_antisymm (w353089 r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have w632629 : J r ≠ 0 := fun h => by simp [h] at w495434
  have hf1 : v489398 w687479 1 (fun j => k j (r j)) ≠ 0 := by rw [w513829 r]; exact smul_ne_zero w632629 h1
  have hfb : v359387 w687479 (fun j => k j (r j)) :=
    ((facts.w625828 w687479 F g x).2.2 hx).2.1 _ ((facts.w625828 w687479 F g _).2.1.2 hf1)
  obtain ⟨ψ', w675202, hψ'⟩ := hD facts.w625828 facts.w188922 F K g φ x (fun j => k j (r j)) w285175 hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : v489398 w687479 φ x = v489398 w687479 (ψ / J r) (fun j => k j (r j)) := by
    rw [w365541, w925802 ψ T, w925802 (ψ / J r), w513829 r, smul_smul, div_mul_cancel₀ _ w632629]
  have w795356 : ψ' = ψ / J r := (((facts.w625828 w687479 F g _).2.2 hfb).1 (v489398 w687479 φ x)).unique hψ' hT'
  have hx1 : v489398 w687479 1 x ≠ 0 := (facts.w625828 w687479 F g x).2.1.1 hx.1
  have w585286 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, w925802 (0 : F), zero_smul, w925802 φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := w378092.2.2.2 ψ' w675202 w585286
  refine ⟨m, ?_⟩
  rw [← hm, w795356, map_div₀, w495434, div_one]

end w439130.w611278.w561494.w596350

namespace w439130.w611278.w561494

public theorem w783392 : w428699 := fun facts w274997 =>
  w596350.w728922 facts w274997 w596350.w188011 w596350.w933304

end w439130.w611278.w561494
