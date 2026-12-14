import P.M08281
import P.M54981
import P.M90348

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

def w176973 (s D₀ E : ℕ) : ℕ :=
  (2 * w518697 s D₀) ^ s * ((w958964 s D₀ + 1) * E)

def w363234 (s m D₀ E h : ℕ) : ℕ :=
  w758756 (w176973 s D₀ E) (w439661 ((2 * w518697 s D₀) ^ s)
    (w958964 s D₀) (w084524 s m D₀ (v840000 E h (w176973 s D₀ E))))

def w044096 (d s m D₀ E h : ℕ) : ℕ :=
  (w176973 s D₀ E + 1) * 3 ^ (2 * d * w363234 s m D₀ E h)

theorem w636754 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (w795580 : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, w321066 ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (w044096 (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (w247049 D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (w247049 D₀ c e).natDegree ≤ w176973 s D₀ E :=
    w830518 D₀ E c e w795580
  have w107972 : ∀ j ≤ w176973 s D₀ E, w321066 ((w247049 D₀ c e).eval (j : K)) ≤
      (w439661 ((2 * w518697 s D₀) ^ s) (w958964 s D₀)
        (w084524 s m D₀ (v840000 E h (w176973 s D₀ E))) : ℕ) := fun j hj =>
    w497698 D₀ _ c e he (j : K) fun i =>
      w222492 (w795580 i) (hh i) hj
  have hcoeff : ∀ t, w321066 ((w247049 D₀ c e).coeff t) ≤
      (w363234 s m D₀ E h : ℕ) := fun t => w726501 hn w107972 t
  refine w861074 σ (w801525 D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold w044096
  push_cast
  gcongr

end w439130.v447140.v204334
