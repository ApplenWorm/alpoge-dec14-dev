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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
theorem w724698 (O : v011500 K (w921064 p)) (X : v287062 O.a) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (X' : v287062 O'.a) (𝒟 : Set (v287062 O'.a)),
      d.w891620 X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, v874542 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        w499469 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, w970258 Y P := by
  obtain ⟨τ, hτ⟩ := w326995.w594552
  obtain ⟨Ω, d, Y, hX, hY, w115762⟩ := w326995.w575997 O X τ
  have w053006 : ∀ t m, ∃ n ≥ m, w326995.w278748 Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, w115762 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := w053006 (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := w053006 (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem w739013 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} (hM : M.v296260 = 1) {X Y P P' : v287062 a}
include hM
private theorem w932513 (h : w970258 X P) (e : Eqv X Y) : w970258 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.w368210, by rw [← e.S hM, h.eq, w938749, w938749, e.w803705]⟩
private theorem w430053 {l l' c c' : ℝ≥0} (h : w970258 (l • X) P) (h' : w970258 (l' • X) P')
    (hc : v874542 P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [v287062.v464683, v287062.v464683, mul_assoc c, e, ← v287062.v464683] at up
  exact up.trans down (hc.smul c c')
private theorem w819075 {l l' : ℝ≥0} (h : w970258 (l • X) P) (h' : w970258 (l' • X) P')
    (hc : v874542 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : v287062 a, w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      w970258 Y Q ∧ v874542 P Q ∧ v874542 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have w618899 : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : v287062 a}, v874542 P Q → v874542 ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [v287062.v660773] using hQ.smul p 1
  refine ⟨w558514 hM h'.w368210 h.w368210 hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [v287062.v660773] using w430053 hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ w618899])
  refine w558514 hM ((w736591 hM).2 h.w368210) h'.w368210 (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [v287062.v464683]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact w430053 hM h' h hc.symm (by field_simp)
end Mono
theorem w980434 {M : w322504.{0} K} {a : w696799 (w921064 p) M} (hM : M.v296260 = 1) {X : v287062 a}
    {𝒟 : Set (v287062 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, v874542 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      w499469 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, w970258 Y P) : Nonempty (w203222 X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → w970258 (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, w883164, w325611⟩ := hP W hW
      have e := w066093 X q 0; rw [add_zero] at e
      refine ⟨P, w883164, fun _ _ => w932513 hM w325611 ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P w883164 w769764 using pick
  have w785914 : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), w970258 (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact w769764 _ q rfl
  refine ⟨⟨_, w739013, P, w785914, fun l _ => hc X hX _ (w883164 l),
    fun l _ l' _ => hc _ (w883164 l) _ (w883164 l'),
    fun l hl l' hl' => w819075 hM (w785914 l hl) (w785914 l' hl') (hc _ (w883164 l) _ (w883164 l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (w883164 l) _ (w883164 l') s t
  obtain ⟨Q, hQ, w447747⟩ := hP W hW
  exact ⟨W, Q, hsum, w447747, hc _ (w883164 l) _ hQ, hc _ (w883164 l') _ hQ⟩
theorem w037334 (O : v011500 K (w921064 p)) (X : v287062 O.a) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (X' : v287062 O'.a),
      d.w891620 X X' ∧ Nonempty (w882689 X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := w724698 O X
  exact ⟨O', d, X', hd, (w980434 O'.one hX hc hs hP).elim fun P => P.w748276 O'.one⟩
end w357961.w080701
