module
public import P.M74610
public import P.M87564
public import P.M26343
public import P.M68164
public import P.M09271

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w358540
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w320320 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (w222901 : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m :=
  w222901.foldr (fun t F => w026286 F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem w135055 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (w222901 : List (L ≃ₐ[ℚ] L)) (hls : w222901.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : w131897) :
    w320320 j c w222901 E (α, t) o =
      if α = none ∧ t ∈ w222901 then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction w222901 generalizing α t with
  | nil => simp [w320320]
  | cons s w222901 ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show w026286 (w320320 j c w222901 E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [w026286]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have w082701 : t ≠ s := fun h => hx (by rw [h])
        simp [w082701]
      · simp [hα]

open Classical in
theorem w643886 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, w849085 n (b i))
    (heq : ∀ τ', τ' ≠ w501155 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w.w356504 P n τ E V)
    (u : 𝓞 L) {V₀ : w131897 → 𝓞 L} (w036344 : v780494 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.v886128.v896483 P n b E' =
        w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (w.w293067 P n (w501155 • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have w242663 : 0 ≤ τ₀ := le_trans (w063112.w814336 _) w036344
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.w293067 P n (t • u)
  let w433116 : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ w501155)).toList
  have w220781 : w433116.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ w433116 ↔ t ≠ w501155 := by intro t; simp [w433116]
  let E₁ := w026286 E (none, w501155) (some (.inr j), w501155) (c w501155)
  have hsplit : w320320 j c (w433116 ++ [w501155]) E = w320320 j c w433116 E₁ := by
    simp only [w320320, List.foldr_append]
    rfl
  have w264725 : (w433116 ++ [w501155]).Nodup := by
    rw [List.nodup_append]
    refine ⟨w220781, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have w745764 : ∀ α t o, w320320 j c w433116 E₁ (α, t) o =
      if α = none then E (none, t) o + w.w293067 P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, w135055 j c _ w264725]
    by_cases hα : α = none
    · have ht : t ∈ w433116 ++ [w501155] := by
        by_cases h : t = w501155
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := w433116.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => w026286 F q.1 q.2.1 q.2.2) E₁ = w320320 j c w433116 E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, w501155) ∧ q.1 ≠ (some (.inr j), w501155) ∧ q.2.1 ≠ (none, w501155) ∧
      q.2.1 ≠ (some (.inr j), w501155) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have w917417 : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine w220781.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : w369767 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : w369767 fun o i => E₁ i o := w883580.w259887 (by simp) hU' (c w501155)
  have hR := w966332 (w.v886128.sys P h7) b hb (i := (none, w501155)) (j := (some (.inr j), w501155)) (by simp) qs
    hoff w917417 hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨w840436, w907243, -⟩ := hR
  refine ⟨w320320 j c w433116 E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert w840436
  · cases α with
    | none =>
      have hsub : {o | w320320 j c w433116 E₁ (none, t) o ≠ w.w293067 P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.w293067 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.w293067 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [w745764 none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.w305434 hP]
      calc v780494 (fun o => w320320 j c w433116 E₁ (none, t) o ≠ w.w293067 P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = v780494 (fun o => w320320 j c w433116 E₁ (none, t) o ≠ w.w293067 P n (t • V₀ o)) := rfl
        _ ≤ w682678.real (({o | E (none, t) o ≠ w.w293067 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.w293067 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ w682678.real ({o | E (none, t) o ≠ w.w293067 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.w293067 P n (t • V (some (.inr j)) o)}) +
            w682678.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (w682678.real {o | E (none, t) o ≠ w.w293067 P n (t • V none o)} +
            w682678.real {o | E (some (.inr j), t) o ≠ w.w293067 P n (t • V (some (.inr j)) o)}) +
            w682678.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact w036344
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : w320320 j c w433116 E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [w745764 (some γ) t o]
        simp
      show v780494 (fun o => w320320 j c w433116 E₁ (some γ, t) o ≠ w.w293067 P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [w883580.w178017.w190463 w.v886128 P h7 n b, w883580.w178017.w190463 w.v886128 P h7 n b, w907243]

end w883580.Field.v690086.w358540
