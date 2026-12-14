module

public import P.M94964
public import P.M60011
public import P.M02777
public import P.M25091
import P.M98224

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
theorem w724698 (O : v011500 K (w921064 p)) (X : v287062 O.a) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (X' : v287062 O'.a) (𝒟 : Set (v287062 O'.a)), d.w891620 X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, v874542 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, w499469 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, w970258 Y P := by
  obtain ⟨τ, hτ⟩ := w326995.w594552
  obtain ⟨Ω, d, Y, w133764, compat, done⟩ := w326995.w575997 O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, w133764, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : w326995.w278748 Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : w326995.w278748 Y n (.adj i)) hn⟩
private theorem w739013 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} (hM : M.v296260 = 1) {X Y P P' : v287062 a}
include hM
private theorem w932513 (h : w970258 X P) (e : Eqv X Y) : w970258 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.w368210, by rw [← e.S hM, h.eq, w938749, w938749, e.w803705]⟩
private theorem w430053 {l l' c c' : ℝ≥0} (h : w970258 (l • X) P) (h' : w970258 (l' • X) P') (hc : v874542 P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [v287062.v464683, v287062.v464683, mul_assoc, e] at h₁
  rw [v287062.v464683] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem w819075 {l l' : ℝ≥0} (h : w970258 (l • X) P) (h' : w970258 (l' • X) P') (hc : v874542 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : v287062 a, w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ w970258 Y Q ∧
      v874542 P Q ∧ v874542 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w918091 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, v874542 P W → v874542 ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [v287062.v660773] using hW.smul p 1
  constructor
  · refine w558514 hM h'.w368210 h.w368210 hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [v287062.v660773] using w430053 hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine w558514 hM ((w736591 hM).2 h.w368210) h'.w368210 (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [v287062.v464683]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div w918091]
    · exact w430053 hM h' h hc.symm (by field_simp)
end Mono
theorem w980434 {M : w322504.{0} K} {a : w696799 (w921064 p) M} (hM : M.v296260 = 1) {X : v287062 a} {𝒟 : Set (v287062 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, v874542 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, w499469 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, w970258 Y P) : Nonempty (w203222 X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → w970258 (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, w785914⟩ := hP W hW
      have e := w066093 X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => w932513 hM w785914 ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem w785914 using ex
  refine ⟨⟨Set.range NNRat.cast, w739013, P, w785914, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine w819075 hM (w785914 l hl) (w785914 l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, w564533⟩ := hP W hW
  exact ⟨W, Q, sum, w564533, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem w037334 (O : v011500 K (w921064 p)) (X : v287062 O.a) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (X' : v287062 O'.a), d.w891620 X X' ∧ Nonempty (w882689 X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := w724698 O X
  obtain ⟨P⟩ := w980434 O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.w748276 O'.one⟩

end w357961.w080701
