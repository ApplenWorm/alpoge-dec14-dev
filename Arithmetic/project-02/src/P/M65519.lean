import P.M74609
import P.M05994
import P.M81433

noncomputable section
namespace w439130.v240138.w327514
open w563048.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [w523590 k F]

def v527048 (E : w385141 k F) (S : Finset (v921748 k F)) (τ : v921748 k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ w169090 E ∧ z₁ ∈ w169090 E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.v121985 (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : v921748 k F, |P.v121985 (z₁ / z₀)| ≤ 1) ∧ (w269440 k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem w674535 (w513829 : v240138.w090445) (hH : v240138.w970130) {E : w385141 k F} {S : Finset (v921748 k F)} {τ : v921748 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (w236986 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, v527048 E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, w253539, w701320, w515110⟩ := v918387 w513829 hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := w602643 w253539 w701320 hpos
  obtain ⟨T, hT⟩ := w826848 hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 w195375 => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ w169090 E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [w108053 w253539]
    exact mul_ne_zero w253539 fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have w007793 := w173727 hy₀ hy₁ w253539 w701320 hαβ
  have w317680 := w602643 (ne α) w007793 hpos
  have w617143 : y₁ - β • y₀ ≠ 0 := fun h => w317680 (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, w007793, fun P hP => ⟨w361121 (hτ P hP) (w515110 P hP).1 (w515110 P hP).2 α,
    w361121 (hτ P hP) (w515110 P hP).1 (w515110 P hP).2 β, w868269 (hτ P hP) (w515110 P hP).1 (w515110 P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, w317680⟩
  · have w702372 := w687568 hy₀ w253539 w701320 hg (hT α hα) P
    have l1 := w687568 hy₀ w253539 w701320 hg (hT β hβ) P
    have m0 := (w904456 (ne α)).1 (mem α) P
    have m1 := (w904456 w617143).1 (mem β) P
    rw [w620740 (ne α) w617143, abs_le]
    constructor <;> omega
  · rw [w246360 (mem α) (mem β) (ne α) w617143 w007793, map_add, w559978, zero_add]

end w439130.v240138.w327514
