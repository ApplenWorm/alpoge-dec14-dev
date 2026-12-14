module

public import P.M81092
public import P.M95385
public import P.M93085
public import P.M02934
public import P.M93714
public import P.M92514
public import P.M79256
public import P.M62551
public import P.M76719

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w143561 (w : w178017 L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : w816080} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.w464112 sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (w916902 : w.w809109 ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (w513829 : ∀ b, w089674 w (J b) R (D b) ε) :
    w089674 w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.w809109 * Fintype.card β * R + 1)
      (∑ b, D b + w.w809109 * sc.T ^ 3) (4 * w.w809109 * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have hc0 : 0 ≤ w.w809109 := by linarith
  obtain ⟨w815779, hXI⟩ := (w834876 (E := X)).mp hX
  let w459056 : (∀ p : (Σ b, σ b), w778835 w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, w778835 w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let w725258 : ∀ b, w131897 → ∀ α : σ b, w778835 w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have w623420 : w369767 fun o (b : β) => w725258 b o := w063112.w523873 hX w459056
  obtain ⟨w904687, w653040⟩ := (w834876 (E := w725258)).mp w623420
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := w945056 (∀ α : σ b, w778835 w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := w513829 b (fun α ω => E ω α) hE
    exact le_trans (Ext.w488754 _ hy.fin) hy.ht
  let w672854 : ∀ b, (w131897 → ∀ α : σ b, w778835 w.D (q b α)) → w.W.M.F := fun b E =>
    w.w551967 (J b) fun α ω => E ω α
  have w913280 : ∀ b, Eqv (w672854 b) := by
    intro b g' E hE
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext α
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext τ'
    exact (w178017.w223076.w228972 w (J b α τ').tow223076).eqv g' (fun ω => E ω α)
      (((w834876 (E := fun α ω => E ω α)).mp hE).1 α)
  have w608411 : ∀ b E, w369767 E → w521195 (w672854 b E) := fun b E hE =>
    (w178017.w805598 w (J b) (fun α ω => E ω α)
      fun α => ((w834876 (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.w551967 (fun p : (Σ b, σ b) => J p.1 p.2) X = w381257 Finset.univ fun b => w672854 b (w725258 b) := by
    haveI : w.W.IsDense := w.toExt.w175832
    have w362383 := w178017.w805598 w (fun p : (Σ b, σ b) => J p.1 p.2) X w815779
    obtain ⟨w176945, hK, hmem, -⟩ := w525773 hXI (x := fun p => w.w713064 (J p.1 p.2) (X p))
      fun p => ⟨(w362383.1 p).2, (w362383.1 p).1⟩
    exact w987104.w139326 hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with w132949 | hNe
  ·
    have h0 : w.w551967 (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold w178017.w551967
      rw [Finset.univ_eq_empty, w199003]
    refine ⟨0, (Ext.IsRat.v665726 (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have w654022 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have w346482 : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with w930953
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]; nlinarith
  have w319086 : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [w930953]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w346482
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := w653040.w731748
  let w220291 : ∀ b, w131897 → ∀ α : σ b, w778835 w.D (q b α) := fun b => w205776 g (w725258 b)
  have w173041 : ∀ b, w369767 (w220291 b) := fun b => (w904687 b).w205776 g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.w809109 * R) (D b + w.w809109 * R * Real.log (2 * R / δ)) ∧
      dist y₀ (w672854 b (w220291 b)) ≤ (w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ w225675 (w962033 y₀) ≤ δ :=
    fun b => w037954.w456798 w (w608411 b _ (w173041 b))
      (w513829 b (fun α ω => w220291 b ω α) (w173041 b)) hR hδ hδ1
  obtain ⟨y, hyR, w590547⟩ := w987104.w314778 w w672854 w913280 w608411
    (fun b => D b + w.w809109 * R * Real.log (2 * R / δ))
    (fun b => (w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ) w220291 w173041 hy₀ I hIn hId
  set w765278 : ℝ := w.w809109 * R + 2 * δ - 2 with w347466
  have w467552 : 1 ≤ w765278 := by rw [w347466]; nlinarith
  have key : ∀ b, ∃ w477336 : w.W.M.F, w.w152852 w477336 ∧ w510657 w477336 δ (w765278 + 2) ∧
      w.v319926 w477336 ≤ D b + w.w809109 * R * Real.log (2 * R / δ) ∧ dist w477336 (y b) ≤ 2 * δ ∧ |w477336.v463997| ≤ 2 * δ := by
    intro b
    obtain ⟨w477336, h1, h2, h3, h4, h5⟩ := (hyR b).v189190 hδ (R' := w765278 + 2) (by rw [w347466]; linarith)
    exact ⟨w477336, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (w765278 + 2) with w677583
  have w424023 := w145776 w hδ hδ1 w467552 (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = w381257 Finset.univ qq := rfl
  rw [hbq, hlen] at w424023
  obtain ⟨hfin, w113729, w292515⟩ := w424023
  have hm := w113729 hne'
  have hr : w080701.w032032 (w381257 Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have w850081 : |(w381257 Finset.univ qq).v463997| ≤ 2 * Fintype.card β * δ := by
    rw [show (w381257 Finset.univ qq).v463997 = ∑ b, (qq b).v463997 from w586851 (h := w.tov166225) _ _]
    calc |∑ b, (qq b).v463997| ≤ ∑ b, |(qq b).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let w366876 : w.v001272 := ⟨∅, fun _ => v887503.o, fun p => (w.v485645 p).w464316⟩
  have w430840 : ∀ z : w.W.M.F, w.w664959 w366876 z = w.v319926 z := fun z => by simp [v166225.w664959, w366876]
  have w774704 : w.v319926 (w381257 Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.w809109 * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.w809109 * S * Real.log (2 * S / δ)) := by
    have h := w292515 w366876
    rw [hsum] at h
    simp only [w430840] at h
    have h2 : ∑ b, w.v319926 (qq b) ≤ ∑ b, (D b + w.w809109 * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.w809109 * R + 2 * δ) := by rw [w677583, w347466]; ring
  have w072677 := w987104.w672425 w879478 hc w916902 hR w654022 hRT w930953 hS'
  have w573381 := Ext.IsRat.w219048 hfin hr
  refine ⟨g⁻¹ • (w381257 Finset.univ qq).w219048, w178017.IsRat.g w (w573381.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.w809109 * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.w809109 * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • w381257 Finset.univ (fun b => w672854 b (w725258 b)) = w381257 Finset.univ fun b => w672854 b (w220291 b) := by
      rw [w093033]
      congr 1
      funext b
      exact w913280 b g (w725258 b) (w904687 b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have w566506 : dist (w381257 Finset.univ qq) (w381257 Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (w381257 Finset.univ qq) (w381257 Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := w121177 _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have w829029 : dist (w381257 Finset.univ qq).w219048 (w381257 Finset.univ fun b => w672854 b (w220291 b)) ≤
        √(∑ b, ((w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (w381257 Finset.univ qq).w219048 (w381257 Finset.univ qq)
        (w381257 Finset.univ fun b => w672854 b (w220291 b))
      have h2 := dist_triangle (w381257 Finset.univ qq) (w381257 Finset.univ y)
        (w381257 Finset.univ fun b => w672854 b (w220291 b))
      have h3 : dist (w381257 Finset.univ qq).w219048 (w381257 Finset.univ qq) = |(w381257 Finset.univ qq).v463997| :=
        w986819 (h := w.tov166225) _
      linarith
    have hsq : ∑ b, ((w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.w809109 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have w313712 : ∀ b, ((w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.w809109 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.w809109 + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.w809109 + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.w809109 + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.w809109 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.w809109 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => w313712 b
        _ = 2 * (w.w809109 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have w032394 := w987104.w626068 w879478 hc hε hK1 (Nat.cast_nonneg _) w346482 w930953
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end w920300.v850939
