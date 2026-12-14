module
public import P.M51897
public import P.M52713

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100.w724293
open w357961 w357961.w904492 w357961.w080701 w903466 w920300.w209100
open w920300.w054518

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {F G : K[X]} {𝔟 : w657597 M}

theorem w460515
    (H : ∀ (F G : K[X]) (𝔟 : w657597 M), IsCoprime F G → 1 ≤ w555703 F G → 𝔟.w015542 →
      w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.v748064 (w004295 (w689577 F G ((0 : K) : OnePoint K))) z ≤
          (w374343 F G (w555703 F G) 𝔟).v748064 (w004295 ((0 : K) : OnePoint K)) ((w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) (s : OnePoint K) (z : M.F) :
    (w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) : ℝ) * 𝔟.v748064 (w004295 (w689577 F G s)) z ≤
      (w374343 F G (w555703 F G) 𝔟).v748064 (w004295 s) ((w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ w555703 F G := le_max_left _ _
  have hG : G.natDegree ≤ w555703 F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := w684669 s
  obtain ⟨α, hα⟩ := w684669 (w689577 F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => w106976 β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => w689577 F G s) hFG
  have w892245 := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => w429592 α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => w689577 F G s) w892245
  set w459039 := w458668 β (w555703 F G) F with w203289
  set w979360 := w458668 β (w555703 F G) G with w417284
  set w367924 := C ((α⁻¹ : GL (Fin 2) K) 1 0) * w979360 + C ((α⁻¹ : GL (Fin 2) K) 1 1) * w459039 with w392273
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * w979360 + C ((α⁻¹ : GL (Fin 2) K) 0 1) * w459039 with w688451
  have w947363 : IsCoprime w367924 G2 := (fibre ∅ 0).1
  have w579418 : (α⁻¹ : GL (Fin 2) K) • w689577 F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have w107972 : w689577 w367924 G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, w579418]
  have w717103 : w555703 w459039 w979360 = w555703 F G := by
    have := (base ∅ 0).2.1
    rw [w405898, w405898] at this
    omega
  have w413458 : w555703 w367924 G2 = w555703 F G := by
    have := (fibre ∅ 0).2.1
    rw [w405898, w405898] at this
    omega
  have hδ2 : 1 ≤ w555703 w367924 G2 := w413458 ▸ hδ
  have w472461 : w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) =
      w698702 ((0 : K) : OnePoint K) (w555703 w367924 G2) (w465446 ((0 : K) : OnePoint K) w367924 G2) := by
    apply w478665 (w203416 hFG hδ _) (w203416 w947363 hδ2 _)
    have h1 := (base Finset.univ (w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) +
      w698702 ((0 : K) : OnePoint K) (w555703 w367924 G2) (w465446 ((0 : K) : OnePoint K) w367924 G2))).2.1
    have h2 := (fibre Finset.univ (w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) +
      w698702 ((0 : K) : OnePoint K) (w555703 w367924 G2) (w465446 ((0 : K) : OnePoint K) w367924 G2))).2.1
    rw [w655345, w655345] at h1 h2
    simp only [hβ, w579418] at h1 h2
    omega
  have hB : w374343 w367924 G2 (w555703 F G) (𝔟.w091073 α) = (w374343 F G (w555703 F G) 𝔟).w091073 β := by
    apply w657597.ext
    funext e
    show w889322.w002886 (w939071 w367924 G2 (w555703 F G) (𝔟.w091073 α).b) e =
      ((w939071 F G (w555703 F G) 𝔟.b).w002886 e).map (w741098 (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [w197896]
    congr 1
    funext e'
    exact (w469194 α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.w091073 α).w015542 := (w657597.w015572 𝔟 α).2.1.2 w028456
  have hH := H w367924 G2 (𝔟.w091073 α) w947363 hδ2 hfin w107972 z
  rw [w107972, ← w472461, w413458, hB, w378811.w645824, w378811.w645824, hβ, hα] at hH
  exact hH

end w920300.w209100.w724293
