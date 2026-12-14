module
public import P.M51302
import P.M26905

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w178017
variable (w : w178017)

theorem w063073 {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.w152852 (y ⊞₂ z) ∧
      w032032 (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : v052466) (K : ℝ), 0 < K → ω.w953472 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, w441784⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, w029106, w596599, w418967⟩ := w357961.w080701.w334004 w.w727006 hy₀ hz₀ hδ hS hS'
  have w221876 : 0 ≤ R := w357961.w080701.w032032.v479103 hy₀.range (w357961.w080701.w280452 _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine v052466.w953472.mono ω (v052466.w965994 ω f w029106 hK (w596599 ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(w418967 P).1.trans hSK, (w418967 P).2.trans (by linarith)⟩

theorem w761885 {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : v052466) (h : ω.w953472 ε fun P => dist (w.A.w420401 P x) (w.A.w420401 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, w441784⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, w029106, w596599, w418967⟩ := w357961.w080701.w334004 w.w727006 hy₀ hz₀ hδ hS hS'
  have w221876 : 0 ≤ R := w357961.w080701.w032032.v479103 hy₀.range (w357961.w080701.w280452 _)
  have hS0 : 0 ≤ S := by linarith
  have hm := v052466.w965994 ω f w029106 hK (w596599 ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := v052466.w953472.exists ω (v052466.w953472.v873474 ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := w357961.w080701.w586893 P y x
  have w367731 := w357961.w080701.w586893 P x' z
  have w532387 : dist (w.A.w420401 P y) (w.A.w420401 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.w420401 P y) (w.A.w420401 P x) (w.A.w420401 P x') (w.A.w420401 P z)
    rw [dist_comm x' z] at w367731
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) ^ 2 + 8 * S * K := (w418967 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w344415 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) := dist_nonneg
  have w579870 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem w429674 (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.w420401 P x) (w.A.w420401 P x') ≤ dist x x' := by
  exact w357961.w080701.w586893 P x x'

theorem v090508.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.v090508 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.v090508 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem v090508.w586441 {x x' : w.A.M.F} {R B e r : ℝ} (h : w.v090508 x R B e) (hx : dist x x' ≤ r) :
    w.v090508 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end w178017

end w883580
