import P.M94776
import P.M09758

noncomputable section
namespace w439130.w906888.w042895.w851393
open MvPolynomial w439130.w906888.w042895

namespace w143476

theorem w138253 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem w935287 (r : ℕ) : w599952 r w000119.w667447.w136368 = w667447.w136368 := rfl

theorem w397865 (r : ℕ) : w599952 r w000119.w667447.v198511 = w667447.v198511 := rfl

theorem w929807 (r : ℕ) : w599952 r w000119.w667447.w073645 = w667447.w073645 := rfl

theorem w410527 (r : ℕ) : w599952 r w000119.w667447.w214677 = w667447.w214677 := rfl

end w143476

open w143476 in
theorem w560817 : w143476 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    w439130.w000119.w851393.w203486 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => w599952 r y.1) Q₁, rename (fun y => w599952 r y.1) Q₂,
    rename (fun y => w599952 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : w000119.w667447 r × Fin 1 => w599952 r y.1)) hQ
  simp only [w439130.w000119.w851393.w368838, w439130.w000119.w851393.w058155, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, w138253, w935287, w397865, w929807,
    w410527] at hR
  have w573381 : (fun i => rename (fun y : w000119.w667447 r × Fin 1 => w599952 r y.1)
      (![X (w000119.w667447.w136368, 0), X (w000119.w667447.v198511, 0)] i)) =
      ![(X w667447.w136368 : MvPolynomial (w667447 r) K), X w667447.v198511] := by
    funext i
    fin_cases i <;> simp [w935287, w397865]
  rw [w573381] at hR
  exact hR

end w439130.w906888.w042895.w851393
