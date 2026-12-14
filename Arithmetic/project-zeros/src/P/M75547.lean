module

public import P.M76218
import P.M95002
import P.M05311
import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w325239
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227 w830403
variable {ι : Type} (𝒢 : ι → v287062 a) {X : v287062 a}
structure v916798 {η ε : ℝ} (Φ : v996760 X η) (Φ' : v996760 X ε) (D : w322504.w976979 M M) : Prop where
  H₀ : Φ'.H₀ = D.w392085 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).w628572 0 x) → D.w392085 x = x
  w050415 : ∀ δ, Φ.v240138 δ → Φ'.v240138 δ
variable {𝒢}
namespace v916798
variable {η η' ε : ℝ} {Φ : v996760 X η} {Φ₁ : v996760 X η'} {Φ' : v996760 X ε} {D D' : w322504.w976979 M M}
theorem v419109 (Φ : v996760 X η) : v916798 𝒢 Φ Φ (w024512.v419109 a).w954380.tow976979 :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : v916798 𝒢 Φ Φ₁ D) (h' : v916798 𝒢 Φ₁ Φ' D') : v916798 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [w322504.w976979.w936682, h.fix x hx, h'.fix x hx]
  w050415 δ hs := h'.w050415 δ (h.w050415 δ hs)
variable (h : v916798 𝒢 Φ Φ' D)
include h
theorem w572674 {x : M.F} (hx : ∀ i, (𝒢 i).w628572 0 x) (y : M.F) : w530770 y x ≤ w530770 (D.w392085 y) x := by
  simpa only [h.fix x hx] using w501434 D y x
theorem w191559 {x x' : M.F} (hx : ∀ i, (𝒢 i).w628572 0 x ∧ (𝒢 i).w628572 0 x') :
    w316019 x x' Φ'.H₀ ≤ w316019 x x' Φ.H₀ := by
  rw [w316019, w316019, h.H₀]
  linarith [h.w572674 (fun i => (hx i).1) Φ.H₀, h.w572674 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, v874542 X (𝒢 i)) (hV : w316019 X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.w392085 Φ.sig := by
  have w249025 : D.w392085 X.V' = X.V' := h.fix _ fun i => (w298941 (hc i)).2
  have h₁ := h.w572674 (fun i => (w298941 (hc i)).1) Φ.H₀
  have h₂ := X.w816516.w572674 (D.w392085 Φ.H₀)
  rw [v996760.sig, v996760.sig, h.H₀, w739792 D, w823820, w249025]
  rw [w823820, w249025, w659468, w659468]
  rw [w316019] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end v916798
variable [IsAlgClosed K] (hM : M.v296260 = 1) (hc : ∀ i, v874542 X (𝒢 i))
include hM hc
theorem w463653 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : v996760 X η,
    ∃ (Φ' : v996760 X ε) (D : w322504.w976979 M M),
      v916798 𝒢 Φ Φ' D ∧ w316019 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := v996760.w836453 hM X hε
  have hB : 0 < w225675 X.w725965 + η + 1 := by linarith [w603083 X.w725965]
  have lim := (w560912.w829514 ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have w253013 := w992269 hM (𝒢 i) n (θ := 0) (by simp) n
  generalize w231339 p (𝒢 i).w224517 n 0 n = c at w253013
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ w253013.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨w253013.w990904 _ (hc i).1, w253013.w990904 _ (hc i).2.1⟩,
      ⟨w253013.w990904 _ (hc i).2.2.1, w253013.w990904 _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => w687287 _ (w253013.w990904 x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show w225675 Φ.H₀ ≤ w225675 X.w725965 + η + 1 by linarith [w663189 Φ])
    (w603083 _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (w253013.w191559 (y := c.w954380.w392085 Φ.H₀) fun _ => c.w560988 _).trans ?_
  rw [w305770]
  linarith
theorem w758712 (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : v996760 X η, ∃ (Φ' : v996760 X ε) (D : w322504.w976979 M M), v916798 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, w316019 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, v916798.v419109 Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := w463653 hM hc i hε hδ
    obtain ⟨η, hη, w867326⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := w867326 Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.w191559 fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end w357961.w080701.w325239
