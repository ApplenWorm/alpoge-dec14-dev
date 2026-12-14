module

public import P.M92897
public import P.M66834
public import P.M97127
import P.M75547
import P.M05311
import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227 w830403 w325239
variable [IsAlgClosed K]
theorem w338304 (hM : M.v296260 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → v287062 a)
    (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : v996760 (𝒢 i₀) ε) (Ψ : v996760 (𝒢 i₀).v757872 ε), Φ.v240138 ε ∧ (∀ i, Φ.w743117 (𝒢 i) ε) ∧
      w530770 Ψ.sig Ψ.w283160 - ε ≤ w530770 Φ.sig (a.w392085 (w825630 p 0 1) Ψ.w283160) := by
  set X := 𝒢 i₀
  have hc : ∀ i, v874542 X (𝒢 i) := h i₀
  obtain ⟨η, hη, w867326⟩ := w758712 hM hc h hε Finset.univ hε
  obtain ⟨j₁, w843862, fibre⟩ := w643508 hM X hη
  obtain ⟨j₂, w123991, w126048⟩ := w643508 hM X.v757872 hε
  set B := w225675 X.v757872.w725965 + ε + (p + 1) / 2 * w225675 (X.v757872.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (w603083 _) hε)
    (mul_nonneg (by positivity) (w603083 _))
  obtain ⟨ϱ, w041845, j, hj, j', hj', θ', w425588, w305471⟩ := w545713 (p := p) hM (w977391 p K) (w252820 p X.w803705) (w572173 X)
    (w646004 X 1).symm (w437253 fun s => by rw [w568373]; exact (X.w863753.w341521 s).1)
    (div_pos hε hB) (max j₁ j₂) (max w843862 w123991)
  obtain ⟨Φ₀, H₀, pos, -, w050415⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left w041845) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, w636055, pos', -, -⟩ := w126048 j (le_of_max_le_right hj) ϱ (le_of_max_le_right w041845) θ' w425588
  rw [← w904430, ← w811398 hM, ← w270094 hM, ← H₀, ← w636055, ← v996760.sig, ← v996760.sig] at w305471
  obtain ⟨Φ, D, cut, small⟩ := w867326 Φ₀
  refine ⟨Φ, Ψ, w245844 (cut.w050415 0 w050415) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.w191559 fun k => w298941 (h i k)).trans (w635588 pos (hc i))
    have two := (cut.w191559 fun k => w485879 (h i k) 2).trans (w571224 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [w814743 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.w392085 (w825630 p 0 1) Ψ.w283160
    have w403448 : ∀ i, (𝒢 i).w628572 0 u := fun i => w832177 pos' (hc i)
    have w476332 := w789651 _ (w476594 (p := p) X.w224517 j' 0 ϱ (w403448 i₀)) (a.w392085 (w825630 p 0 1) Ψ.sig)
    have w994276 := w000746 u ((w231339 p X.w224517 j' 0 ϱ).w954380.w392085 (a.w392085 (w825630 p 0 1) Ψ.sig)) Φ₀.sig
    have err : w225675 u * dist ((w231339 p X.w224517 j' 0 ϱ).w954380.w392085 (a.w392085 (w825630 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, w750800]
      exact (mul_le_mul (w795898 Ψ) w305471 dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [w044525 u, w044525 u] at w994276
    rw [cut.sig hc (w635588 pos X.w863753), ← w909138 a (w825630 p 0 1)]
    linarith [cut.w572674 w403448 Φ₀.sig]
theorem w620421 (hM : M.v296260 = 1) (d : w202324 a b) {X : v287062 a} {X' : v287062 b} (hX : d.w891620 X X')
    (z : N.F) (hz : w560912.w746031 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : v996760 X ε) (Ψ : v996760 X.v757872 ε), (∀ Z, Φ.v010796 ε Z) ∧ (∀ Y, Φ.v973332 ε Y) ∧ (∀ Z, Ψ.v010796 ε Z) ∧
      (∀ Y, Ψ.v973332 ε Y) ∧ w530770 (d.w392085 (a.w392085 (w825630 p 0 1) Ψ.sig)) z - ε ≤ w530770 (d.w392085 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := w767121 hX
  obtain ⟨w150348, w650810⟩ := w409606 hM (w572173 X) (w646004 X 1).symm (w351248 X.w803705) (w160910 X) (0 : K)
    d.tow976979 (hV ▸ hV' ▸ X'.w816516 :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, w843862, fibre⟩ := w643508 hM X hε
  obtain ⟨j₂, w123991, w126048⟩ := w643508 hM X.v757872 hε
  obtain ⟨θ, hθ, θ', w425588, le⟩ := w650810 (max w150348 (max w843862 w123991)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, w214530, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left w843862 w123991)) θ hθ
  obtain ⟨Ψ, w636055, pos', var', -⟩ := w126048 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right w843862 w123991)) θ' w425588
  rw [← w811398 hM, ← w270094 hM, ← w214530, ← w636055] at le
  exact ⟨Φ, Ψ, fun Z => v685013 (pos Z) hε.le, var, fun Z => v685013 (pos' Z) hε.le, var', le⟩

end w357961.w080701
