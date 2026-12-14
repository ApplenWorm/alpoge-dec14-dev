module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w311452
open Finset Real
open scoped Classical

theorem w309391 {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have w307765 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases w307765.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have w713276 : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast w713276.card_pos
  have w513829 : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have w703883 : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [w703883] at w513829
  simp only [smul_eq_mul, ← Finset.mul_sum] at w513829
  have w463900 : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at w513829
    exact le_of_mul_le_mul_left w513829 (by positivity)
  have w354342 : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl w354342, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem w063573 {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace w403676
variable {Ω α β : Type}

theorem w738166 (μ : w387988.w898504.w403676 Ω) (P E : Ω → Prop) :
    μ.w987722 P = μ.w987722 (fun ω => P ω ∧ E ω) + μ.w987722 (fun ω => P ω ∧ ¬ E ω) := by
  simp only [w387988.w898504.w403676.w987722]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem w848852 (μ : w387988.w898504.w403676 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.w987722 (fun ω => E ω ∧ Y ω = y) = μ.w987722 E := by
  simp only [w387988.w898504.w403676.w987722]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem w623103 (μ : w387988.w898504.w403676 Ω) (hμ : μ.w249543) : μ.w987722 (fun _ => True) = 1 := by
  simp only [w387988.w898504.w403676.w987722]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem w089765 {γ : Type} (μ : w387988.w898504.w403676 Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.w536605 (fun ω => e (X ω)) = μ.w536605 X := by
  simp only [w387988.w898504.w403676.w536605]
  have w102701 : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [w102701, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem w896006 (μ : w387988.w898504.w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.w987722 fun ω => E ω ∧ Y ω = y) + μ.w987722 (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have w579418 : ∀ v ∈ F, v ∉ s → (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v w498977 hvs
    simp only [w387988.w898504.w403676.w987722]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, w573381, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨w498977, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 w498977).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← w573381]
    · rw [← w573381]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v w498977 hvs => by rw [w579418 v w498977 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v w498977 hvs => w579418 v w498977 hvs).symm
  have h3 : ∑ v ∈ F, (μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω) = μ.w987722 fun ω => E ω ∧ Y ω = y := by
    simp only [w387988.w898504.w403676.w987722]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v w573381 => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 w573381).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v w573381 => ?_) ?_) hk
    · exact (Finset.mem_filter.1 w573381).2
    · intro v w573381 v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub w573381)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.w987722 fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact w309391 s _ k hnn hcard

end w403676

variable {Ω α β : Type}

theorem w373142 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (w926297 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (w264725 : #(μ.supp.image X) ≤ n) :
    μ.w974530 X Y ≤ Real.log 2 + Real.log M + μ.w987722 (fun ω => ¬ G ω) * Real.log n := by
  have w373821 : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) w264725
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.w987722 P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.w987722 fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.w987722 fun ω => ¬ G ω ∧ Y ω = y with hh
  have w423081 : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v) - negMulLog (μ.w987722 fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [w403676.w738166 μ _ G]
      exact w063573 (hnn _) (hnn _)
    have hY : μ.w987722 (fun ω => Y ω = y) = g y + h y := by
      rw [w403676.w738166 μ _ G]
      simp only [hg, hh, w387988.w898504.w403676.w987722]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := w309391 (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := w403676.w896006 μ hμ X Y G y M (w926297 y)
    have hB := w403676.w896006 μ hμ X Y (fun ω => ¬ G ω) y n (by convert w373821 y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.w987722 fun ω => (X ω, Y ω) = v)) (by
      intro v w573381
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 w573381
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum w423081
  rw [Finset.sum_sub_distrib] at key
  simp only [w387988.w898504.w403676.w974530, w387988.w898504.w403676.w536605]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.w987722 G := w403676.w848852 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.w987722 fun ω => ¬ G ω := w403676.w848852 μ _ Y
  have w446516 := w403676.w738166 μ (fun _ => True) G
  simp only [true_and] at w446516
  rw [w403676.w623103 μ hμ] at w446516
  have w260099 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have w912953 : μ.w987722 G ≤ 1 := by linarith
  nlinarith

theorem w278143 {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem w693795 (s : Finset Ω) (E : Ω → Prop) :
    (w403676.v656763 s).w987722 E = #(s.filter E) / #s := by
  simp only [w387988.w898504.w403676.w987722, w387988.w898504.w403676.v656763, Finset.sum_const, nsmul_eq_mul]
  ring

theorem w656302 (s : Finset Ω) (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [w387988.w898504.w403676.v656763, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem w342128 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem w233283 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem w427665 (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (w403676.v656763 (A ×ˢ B ×ˢ C)).w536605 (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (w403676.v656763 (A ×ˢ B ×ˢ C)).w536605 (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have w901280 : S.Nonempty := hA.product (hB.product hC)
  have w633376 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have w102701 : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, w573381, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, w573381⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, w573381⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, w573381, rfl⟩
  have w300820 : ∀ v, ∀ b ∈ B, (w403676.v656763 S).w987722 (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (w403676.v656763 S).w987722 (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [w693795, w693795]
    have e1 := w233283 A B C (fun p => F p = v) hb
    have e2 := w342128 A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self w633376.ne', mul_one]
  simp only [w387988.w898504.w403676.w536605]
  have hsupp : (w403676.v656763 S).supp = S := rfl
  rw [hsupp, w102701, Finset.sum_product]
  have w220495 : ∀ v, ∑ b ∈ B, negMulLog ((w403676.v656763 S).w987722 fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((w403676.v656763 S).w987722 fun ω => F (ω.1, ω.2.2) = v) +
        (w403676.v656763 S).w987722 (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [w300820 v b hb], Finset.sum_const, nsmul_eq_mul,
      w278143 w633376]
  rw [Finset.sum_congr rfl fun v _ => w220495 v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := w403676.w848852 (w403676.v656763 S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, w403676.w623103 _ (w656302 S w901280), one_mul]

end Uniform

theorem w107774 {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [w387988.w898504.w403676.w974530]
  have hrel := w403676.w089765 (w403676.v656763 (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (w403676.v656763 (A ×ˢ B ×ˢ C)).w536605 (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (w403676.v656763 (A ×ˢ B ×ˢ C)).w536605 (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, w427665 A B C hA hB hC (fun p => (X p, Y p)),
    w427665 A B C hA hB hC Y]
  ring

end w387988.w898504.w311452
