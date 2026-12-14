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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227 w830403 w325239
variable [IsAlgClosed K]
theorem w338304 (hM : M.v296260 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → v287062 a)
    (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : v996760 (𝒢 i₀) ε) (Ψ : v996760 (𝒢 i₀).v757872 ε), Φ.v240138 ε ∧ (∀ i, Φ.w743117 (𝒢 i) ε) ∧
      w530770 Ψ.sig Ψ.w283160 - ε ≤ w530770 Φ.sig (a.w392085 (w825630 p 0 1) Ψ.w283160) := by
  set X := 𝒢 i₀
  have hc : ∀ i, v874542 X (𝒢 i) := h i₀
  have hβ : w560912.w880964 (X.h 1) (X.f 1) := (w646004 X 1).symm
  obtain ⟨η, hη, w867326⟩ := w758712 hM hc h hε Finset.univ hε
  obtain ⟨j₁, w843862, w342715⟩ := w643508 hM X hη
  obtain ⟨j₂, w123991, w217880⟩ := w643508 hM X.v757872 hε
  obtain ⟨B, hB, w287275⟩ : ∃ B > 0, w225675 X.v757872.w725965 + ε + (p + 1) / 2 * w225675 (X.v757872.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, w041845, j, hj, j', hj', θ', w425588, w305471⟩ := w545713 hM (w977391 p K) (w252820 p X.w803705) (w572173 X)
    hβ (w437253 fun s => by rw [w568373]; exact (X.w863753.w341521 s).1)
    (div_pos hε hB) (max j₁ j₂) (max w843862 w123991)
  obtain ⟨Φ₀, w946323, w838366, -, w142682⟩ := w342715 j' (le_of_max_le_left hj') ϱ (le_of_max_le_left w041845) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, w831623, -⟩ := w217880 j (le_of_max_le_right hj) ϱ (le_of_max_le_right w041845) θ' w425588
  obtain ⟨Φ, D, cut, small⟩ := w867326 Φ₀
  refine ⟨Φ, Ψ, w245844 (cut.w050415 0 w142682) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [w814743 (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.w191559 fun k => w298941 (h i k), w635588 w838366 (hc i)]
    · linarith [cut.w191559 fun k => w485879 (h i k) 2, w571224 w838366 (hc i)]
  have hd : dist ((w231339 p X.w224517 j' 0 ϱ).w954380.w392085 (a.w392085 (w825630 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, v996760.sig, v996760.H₀, w946323, w811398 hM X, v996760.sig, v996760.H₀, hΨ, w270094 hM X hβ]
    exact w305471
  set c := w231339 p X.w224517 j' 0 ϱ
  set u := a.w392085 (w825630 p 0 1) Ψ.w283160
  set w := a.w392085 (w825630 p 0 1) Ψ.sig
  have hn : w225675 u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [w750800 a (w825630 p 0 1) Ψ.w283160, w795898 Ψ]) hε.le
  rw [← w909138 a (w825630 p 0 1), cut.sig hc (w635588 w838366 X.w863753)]
  linarith [w789651 c (w476594 X.w224517 j' 0 ϱ (w832177 w831623 (hc i₀))) w, w044525 u Φ₀.sig,
    w000746 u (c.w954380.w392085 w) Φ₀.sig, w044525 u (c.w954380.w392085 w), mul_le_mul_of_nonneg_left hd
    (w603083 u), cut.w572674 (fun i => w832177 w831623 (hc i)) Φ₀.sig]

theorem w620421 (hM : M.v296260 = 1) (d : w202324 a b) {X : v287062 a} {X' : v287062 b}
    (hX : d.w891620 X X') (z : N.F) (hz : w560912.w746031 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : v996760 X ε) (Ψ : v996760 X.v757872 ε), (∀ Z, Φ.v010796 ε Z) ∧ (∀ Y, Φ.v973332 ε Y) ∧ (∀ Z, Ψ.v010796 ε Z) ∧
      (∀ Y, Ψ.v973332 ε Y) ∧ w530770 (d.w392085 (a.w392085 (w825630 p 0 1) Ψ.sig)) z - ε ≤ w530770 (d.w392085 Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := w767121 hX
  have ho := X'.w816516
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨w150348, off⟩ := w409606 hM (w572173 X) (w646004 X 1).symm _ (w160910 X) (0 : K)
    d.tow976979 ho z hz hε
  obtain ⟨j₁, w843862, w342715⟩ := w643508 hM X hε
  obtain ⟨j₂, w123991, w217880⟩ := w643508 hM X.v757872 hε
  obtain ⟨θ, hθ, θ', w425588, hle⟩ := off (max w150348 (max w843862 w123991)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := w342715 _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, w831623, w593148, -⟩ := w217880 _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' w425588
  refine ⟨Φ, Ψ, fun Z => v685013 (pos Z) hε.le, var, fun Z => v685013 (w831623 Z) hε.le, w593148, ?_⟩
  rw [v996760.sig, v996760.sig, v996760.H₀, v996760.H₀, hΦ, hΨ, w811398 hM X, w270094 hM X (w646004 X 1).symm]
  exact hle

end w357961.w080701
