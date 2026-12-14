import P.M00387

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private theorem w677302 (M : v827334 K δ Λ) (ι : K →+* w340002) (w775528 : w569116 Ω) (y : Ω)
    (hM : M.w597018 ι w775528 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y
        (.C M.R) * w775528.d u +
        (p.2 : Ω) * w775528.d (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.R)) * u)
        (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y A / v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y
            (.C M.Δ) ^ (k + 1)) =
      v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (w147541 M l A k) /
        v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [w147541]
  | cons p l ih =>
    rw [List.foldl_cons, w942190 M ι w775528 y hM, ih]
    simp only [w147541, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem w337378 (M : v827334 K δ Λ) (ι : K →+* w340002) (w775528 : w569116 Ω) (y : Ω)
    (hM : M.w597018 ι w775528 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    w775528.v407508 (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.R)) N m
        (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y A / v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y
            (.C M.Δ)) =
      v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (w668750 M N m A) /
        v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := w677302 M ι w775528 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end w403962.w578840
