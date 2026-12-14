module
public import P.M43688

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : w566519} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section w024707
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def w072609 (v : ℕ → w131897 → 𝓞 L) (h j : ℕ) : w131897 → 𝓞 L := if j < h then fun o => w136914 b (G.X j o) else v j

def w356836 (v : ℕ → w131897 → 𝓞 L) (r : ℕ) (x : w131897 → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → w131897 → 𝓞 L :=
  fun α => α.elim x fun β => G.w072609 v r (G.w023968 r (some β))

theorem w313476 (v : ℕ → w131897 → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.w356836 v r (G.w072609 v h r) (G.v558972 r hr j) = G.w072609 v h j := by
  unfold v558972
  split_ifs with a1 a2 a3
  · simp only [w356836, Option.elim, w023968, w072609, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.w072609 v r (r + 1 + (j - r - 1)) = G.w072609 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold w072609
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end w024707

theorem w253970 (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : v921748 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → w131897 → 𝓞 L) (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)]
    (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (w990159 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (w827376 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, w369767 fun o => w909024 (w.v072991 1) (w827376 j) (v j o))
    (hiv : ∀ j < G.n, w.w623945 1 (fun o => w909024 (w.v072991 1) (w827376 j) (v j o)) = v j)
    (w267844 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.w937997 sc (G.w504901 C k) (G.w356836 v k (w.w623945 1 (G.X k))) x →
      w.w937997 sc (G.w504901 C k) (G.w356836 v k (v k)) x' →
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • x')) ((w.v485645 p₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.v485645 p₀).v885041 (g.β.toNNReal • w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 =>
        (w990159 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (w827376 w212697.1) (v w212697.1 o)))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.v072991 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have w160907 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have w857782 : 1 ≤ sc.T := by nlinarith
  have hc : w.w809109 ≤ sc.T := by
    by_cases h1 : w.w809109 ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.w654594.2.2.2
  have hω : w.w231743 sc.ω := hF.w654594.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with w143865 | hnpos
  · simp [w612997, w143865, w381257]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.w990750 p.1) (fun p => w827376 p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let w119405 : ∀ i, w.w223076 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).w321324 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => w611616 (G.n - p.1) p.1 p.2
    | .inr p => w990159 (G.n - p.1) p.1 p.2
  let w603599 : ∀ i, w131897 → w778835 w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => w909024 (w.v072991 1) (w827376 p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => w381257 (sh h) fun i => (w119405 i).Y (w603599 i)
  have w982632 : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.w937997 sc (G.w504901 C r) (G.w356836 v r (G.w072609 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine w947066 w G C hr hF.w804391 (sh h) cd lb ?_ ?_ ?_ q w119405 hc hω w603599 ?_ _ ?_ hF.w694187 hF.share
      hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases w937123 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, w937123], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.w522353 (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.w313476 v hr h1 h2 (by omega)]
        simp only [w072609, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.w313476 v hr h1 h2 (by omega)]
        simp only [w072609, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have w329783 : w.w937997 sc (G.w504901 C (G.n - 1)) (G.w356836 v (G.n - 1) (G.w072609 v G.n (G.n - 1)))
      (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) := by
    have hr : G.n - 1 < G.n := by omega
    exact w947066 w G C hr hF.w804391 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.w990750 p.1) (fun p => w611616 (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.w522353 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.w356836 v (G.n - 1) (G.w072609 v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.w313476 v hr (by omega) (by omega) hj.le]
        simp only [w072609, if_pos hj])
      hF.w694187 hF.share hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
  let B : w.W.M.F := w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 =>
    (w990159 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (w827376 w212697.1) (v w212697.1 o)
  have w518844 : w.w937997 sc (G.w504901 C 0) (G.w356836 v 0 (G.w072609 v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact w947066 w G C hr hF.w804391 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => w827376 p.1) (fun p => w990159 (G.n - p.1) p.1 p.2) hc hω
      (fun p o => w909024 (w.v072991 1) (w827376 p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.w356836 v 0 (G.w072609 v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.w313476 v hr le_rfl (by omega) hj.le]
        simp only [w072609, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.w694187 hF.share hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616 else Q h
  let f := fun h => (w.v485645 p₀).v885041 (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.w937997 sc (G.w504901 C k) (G.w356836 v k (w.w623945 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.w623945 1 (G.X k) = G.w072609 v (k + 1) k := by
        unfold w072609
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases w999132 : k + 1 = G.n
      · have hP : P (k + 1) = G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616 := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos w999132]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [w999132]
        exact w329783
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, w999132]
        rw [hP]
        exact w982632 k hk (k + 1) (by omega) le_rfl
    have hx' : w.w937997 sc (G.w504901 C k) (G.w356836 v k (v k)) (P k) := by
      have e1 : v k = G.w072609 v k k := by simp [w072609]
      rw [e1]
      by_cases w532320 : k = 0
      · subst w532320
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact w518844
      · have hP : P k = Q k := by simp [P, w532320, show k ≠ G.n by omega]
        rw [hP]
        exact w982632 k hk k le_rfl (by omega)
    exact w267844 k hk (P (k + 1)) (P k) hx hx'
  have w033192 := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.v485645 p₀).v885041 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.v485645 p₀).v885041 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact w033192.trans hsum

end w883580.Field.w865716
