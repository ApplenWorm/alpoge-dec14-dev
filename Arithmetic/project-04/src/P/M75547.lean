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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem v419109 (Φ : v996760 X η) : v916798 𝒢 Φ Φ (w024512.v419109 a).w954380.tow976979 := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : v916798 𝒢 Φ Φ₁ D) (h' : v916798 𝒢 Φ₁ Φ' D') : v916798 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, w322504.w976979.w936682]
  fix x hx := by rw [w322504.w976979.w936682, h.fix x hx, h'.fix x hx]
  w050415 δ hδ := h'.w050415 δ (h.w050415 δ hδ)
variable (h : v916798 𝒢 Φ Φ' D)
include h
theorem w572674 {x : M.F} (hx : ∀ i, (𝒢 i).w628572 0 x) (y : M.F) : w530770 y x ≤ w530770 (D.w392085 y) x := by
  simpa only [h.fix x hx] using w501434 D y x
theorem w191559 {x x' : M.F} (hx : ∀ i, (𝒢 i).w628572 0 x ∧ (𝒢 i).w628572 0 x') :
    w316019 x x' Φ'.H₀ ≤ w316019 x x' Φ.H₀ := by
  rw [w316019, w316019, h.H₀]
  linarith [h.w572674 (fun i => (hx i).1) Φ.H₀, h.w572674 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, v874542 X (𝒢 i)) (hV : w316019 X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.w392085 Φ.sig := by
  have V := h.fix X.V fun i => (w298941 (hc i)).1
  have V' := h.fix X.V' fun i => (w298941 (hc i)).2
  have w403448 := w033369 D (by rw [V, V']; exact X.w816516) (X.w816516.w943628 (neg_nonpos.1 hV))
  rw [v996760.sig, v996760.sig, w739792 D (by rw [w823820, w659468, w659468, w403448.2.2]), w823820, V',
    h.H₀]
end v916798

variable [IsAlgClosed K] (hM : M.v296260 = 1) (hc : ∀ i, v874542 X (𝒢 i))
include hM hc
theorem w463653 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : v996760 X η,
    ∃ (Φ' : v996760 X ε) (D : w322504.w976979 M M), v916798 𝒢 Φ Φ' D ∧ w316019 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := v996760.w836453 hM X hε
  obtain ⟨κ, small, hκ⟩ := ((w390638 (E := fun κ => 2 * κ * (w225675 X.w725965 + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have w484530 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (w484530.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, w041845⟩ := ((w560912.w829514 ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have w253013 := w992269 hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := w231339 p (𝒢 i).w224517 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, w050415⟩ := cut Φ c w253013.inv fun n _ =>
    ⟨w253013.w990904 _ (w485879 (hc i) n).1, w253013.w990904 _ (w485879 (hc i) n).2⟩
  refine ⟨Φ', c.w954380, ⟨hH _, fun x hx => w687287 c (w253013.w990904 x (hx i)), w050415⟩, ?_⟩
  have w403448 : w560912.w746031 c.z c.z' Φ'.H₀ := by
    rw [v996760.H₀, hH]
    exact fun _ => c.w560988 _
  refine (w253013.w191559 w403448).trans (le_trans ?_ small)
  gcongr
  · exact w603083 _
  · linarith
  · exact w663189 Φ'
theorem w758712 (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : v996760 X η, ∃ (Φ' : v996760 X ε) (D : w322504.w976979 M M), v916798 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, w316019 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .v419109 Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := w463653 hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', w583038, w582571⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans w583038, (Finset.forall_mem_cons _ _).2 ⟨w582571, fun k hk => ?_⟩⟩
    exact (w583038.w191559 fun m => w485879 (h k m) 0).trans (small k hk)

end w357961.w080701.w325239
