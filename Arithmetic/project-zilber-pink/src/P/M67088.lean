module
public import P.M69481
public import P.M65344

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace v887503
open w357961 w357961.w080701 w903466

theorem w405745 {ω : v052466} {S l : ℝ} (hS : 1 ≤ S) (w011886 : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : w496956 l e) :
    w263960 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold w710744
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold w710744
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold w710744
    simp
  · unfold w710744
    dsimp only
    rw [if_neg (by omega)]
  · unfold w710744
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using w011886 P hP⟩

theorem w476660 {w : w178017} {ω : v052466} {S G l : ℝ} (hreg : w913560 ω S G)
    (w011886 : ∀ P ∈ ω.S, Real.log P ≤ S) : w792711 w ω S G l := by
  intro e q q' _ _ B err he hq hq' w985840 hB w032394 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := w178017.v753664.v092244 hreg (w405745 hS1 w011886 he) (by simp; linarith [hreg.1]) hq hq' (fun _ => w985840) hB w032394 h
  refine w463491 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end v887503
end w883580
