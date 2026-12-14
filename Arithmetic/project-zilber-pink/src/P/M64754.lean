import Mathlib
import P.M31849

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem w698442 {q : w427199 n ℂ} (hq : qᴴ = q) (w985840 : q * q = q) (A : w427199 n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * w985840 * Aᴴ

theorem w837971 {p : w427199 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : w427199 n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem w657131 {p q : w427199 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (w985840 : q * q = q) (N : w427199 n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * w985840 * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem w860627 {p q : w427199 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (w985840 : q * q = q) (N : w427199 n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have w724704 : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) w985840
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [w657131 hp hpp hq w985840, w657131 hp hpp hq' w724704, w837971 hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem w914418 (A : w427199 n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem w045022 {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem w635443 {t p q N w539071 : w427199 n ℂ} (w654578 : t * t = 1) (hN : Nᴴ = t * w539071 * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (w985840 : q * q = q)
    (w504903 : t * p = p ∨ t * p = -p) (w020806 : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * w539071)‖ ≤ (trace (t * w539071 * t * N)).re ∧ (trace (p * N * q * w539071) = 0 → p * N * q = 0) := by
  have w451192 : w539071 = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(w654578 * w539071 * t * t) - w539071 * w654578
  have c : trace (p * N * q * w539071) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [w451192, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * w539071) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * w539071) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases w504903 with h1 | h1 <;> rcases w020806 with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := w657131 hp hpp hq w985840 N
  have h0 := w914418 (p * N * q)
  have hs : trace (t * w539071 * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← w860627 hp hpp hq w985840 N, ← hN, trace_mul_comm]
  have w183657 : ‖trace (p * N * q * w539071)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← w045022 h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [w183657, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (w914418 (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (w914418 ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem w074773 {B w962288 P A A' : w427199 n ℂ} (w808111 : B * w962288 = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * w962288)ᴴ = B * A' * w962288 := by
  have w230865 : w962288ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, w808111, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(w962288ᴴ * Aᴴ * Bᴴ) * w808111 + w962288ᴴ * Aᴴ * hP * w962288 + w962288ᴴ * h * w962288 -
    w962288ᴴ * hP * A' * w962288 + w230865 * B * A' * w962288

theorem w499946 {B w962288 K θ a : w427199 n ℂ} (w808111 : B * w962288 = 1) (hBB' : w962288 * B = 1) (hP : Bᴴ * B = -(K * θ))
    (w145591 : θᴴ * K = K * θ) (w175679 : (B * θ * w962288)ᴴ = B * θ * w962288) (w350689 : a * a = a) (w158765 : aᴴ * K = K * a)
    (w773225 : θ * a = a ∨ θ * a = -a) :
    (B * a * w962288)ᴴ = B * a * w962288 ∧ (B * a * w962288) * (B * a * w962288) = B * a * w962288 ∧
    ((B * θ * w962288) * (B * a * w962288) = B * a * w962288 ∧ (B * a * w962288) * (B * θ * w962288) = B * a * w962288 ∨
     (B * θ * w962288) * (B * a * w962288) = -(B * a * w962288) ∧ (B * a * w962288) * (B * θ * w962288) = -(B * a * w962288)) := by
  have hH : (B * a * w962288)ᴴ = B * a * w962288 := by
    refine w074773 w808111 hP ?_
    rcases w773225 with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * w145591 - c * K - w158765 + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * w145591 - c * K + w158765 + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * w962288 + B * w350689 * w962288, ?_⟩
  rcases w773225 with h | h
  · have e : (B * θ * w962288) * (B * a * w962288) = B * a * w962288 := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * w962288 + B * h * w962288
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, w175679] at this
  · have e : (B * θ * w962288) * (B * a * w962288) = -(B * a * w962288) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * w962288 + B * h * w962288
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, w175679] at this

theorem w782007 {B w962288 : w427199 n ℂ} (hBB' : w962288 * B = 1) (X : w427199 n ℂ) : trace (B * X * w962288) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem w019204 {K θ G w452882 π π₀ B w962288 : w427199 n ℂ} (w808111 : B * w962288 = 1) (hBB' : w962288 * B = 1) (hB : Bᴴ * B = -(K * θ))
    (w232930 : θ * θ = 1) (w145591 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * w452882)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (w094685 : π₀ * π₀ = π₀) (w423175 : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * w452882)‖ ≤ (trace (θ * w452882 * θ * G)).re ∧ (trace (π * G * π₀ * w452882) = 0 → π * G * π₀ = 0) := by
  have w175679 : (B * θ * w962288)ᴴ = B * θ * w962288 := w074773 w808111 hB (by linear_combination (norm := noncomm_ring) -(w145591 * θ))
  have w055025 : (B * G * w962288)ᴴ = B * (θ * w452882 * θ) * w962288 :=
    w074773 w808111 hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * w232930 * w452882 * θ)
  obtain ⟨w816214, w584435, w485854⟩ := w499946 w808111 hBB' hB w145591 w175679 hp1 hp2 hp3
  obtain ⟨w668608, w701602, w147868⟩ := w499946 w808111 hBB' hB w145591 w175679 w094685 w423175 hq3
  have w654578 : (B * θ * w962288) * (B * θ * w962288) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * w962288 + B * w232930 * w962288 + w808111
  have hN : (B * G * w962288)ᴴ = (B * θ * w962288) * (B * w452882 * w962288) * (B * θ * w962288) := by
    rw [w055025]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * w452882 * w962288 * B * θ * w962288) - B * θ * w452882 * hBB' * θ * w962288
  have core := w635443 w654578 hN w816214 w584435 w668608 w701602 (w485854.imp (·.1) (·.1)) (w147868.imp (·.2) (·.2))
  have e1 : (B * π * w962288) * (B * G * w962288) * (B * π₀ * w962288) * (B * w452882 * w962288) = B * (π * G * π₀ * w452882) * w962288 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (w962288 * B) * π₀ * (w962288 * B) * w452882 * w962288 +
      B * π * G * hBB' * π₀ * (w962288 * B) * w452882 * w962288 + B * π * G * π₀ * hBB' * w452882 * w962288
  have e2 : (B * θ * w962288) * (B * w452882 * w962288) * (B * θ * w962288) * (B * G * w962288) = B * (θ * w452882 * θ * G) * w962288 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * w452882 * (w962288 * B) * θ * (w962288 * B) * G * w962288 +
      B * θ * w452882 * hBB' * θ * (w962288 * B) * G * w962288 + B * θ * w452882 * θ * hBB' * G * w962288
  have w694113 : (B * π * w962288) * (B * G * w962288) * (B * π₀ * w962288) = B * (π * G * π₀) * w962288 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (w962288 * B) * π₀ * w962288 + B * π * G * hBB' * π₀ * w962288
  rw [e1, w782007 hBB', e2, w782007 hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [w694113] at h0
  linear_combination (norm := noncomm_ring) w962288 * h0 * B - hBB' * (π * G * π₀) * (w962288 * B) - (π * G * π₀) * hBB'

theorem w596019 {A B : w427199 n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem w001577 {A B : w427199 n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem w573851 (A : w427199 n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem w324036 (A : w427199 n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem w022766 : w513712 := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨w858269, a0, hS⟩ : ∃ S : w427199 D.n ℝ, Sᵀ = S ∧ S * S = -(w825663 D.L ℝ * w581521.L.w178655 D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨w669257, w575353⟩ := (isUnit_of_mul_isUnit_left (x := w858269) (y := w858269) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have w228715 := mul_eq_one_comm.1 w575353
  have w205450 : (w825663 D.L ℝ).map ((↑) : ℝ → ℂ) = w825663 D.L ℂ := by ext i j; simp [w825663]
  have w552198 : (w825663 D.L ℚ).map ((↑) : ℚ → ℂ) = w825663 D.L ℂ := by ext i j; simp [w825663]
  have w858620 : (w581521.L.w178655 D.L x)ᵀ * w825663 D.L ℝ = w825663 D.L ℝ * w581521.L.w178655 D.L x := by
    have e := w581521.L.w003932 (L := D.L) x
    simp only [w581521.L.w178655, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := w581521.L.w954675.w825663 hg hgg
  have w633919 : w926680.w871141 g.1 * w926680.w871141 g⁻¹.1 = 1 := by
    simp only [w926680.w871141]
    rw [← w001577, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have w735714 : (w926680.w871141 g.1)ᴴ * w825663 D.L ℂ * w926680.w871141 g.1 = w825663 D.L ℂ := by
    simp only [w926680.w871141]
    rw [w324036, ← w552198, ← w001577, ← w001577, hgk]
  have hGK : (w926680.w871141 g.1)ᴴ * w825663 D.L ℂ = w825663 D.L ℂ * w926680.w871141 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((w926680.w871141 g.1)ᴴ * w825663 D.L ℂ) * w633919 + w735714 * w926680.w871141 g⁻¹.1
  have w232930 : θ * θ = 1 := by
    rw [hθ, ← w596019, w581521.L.w310680 h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have w145591 : θᴴ * w825663 D.L ℂ = w825663 D.L ℂ * θ := by
    rw [hθ, w573851, ← w205450, ← w596019, ← w596019, w858620]
  have w632791 : -(w825663 D.L ℝ * w581521.L.w178655 D.L x) = w858269ᵀ * w858269 := by rw [a0, hS]
  have hB : (w858269.map ((↑) : ℝ → ℂ))ᴴ * w858269.map (↑) = -(w825663 D.L ℂ * θ) := by
    rw [w573851, ← w596019, ← w632791, hθ, ← w205450, ← w596019]
    ext i j
    simp
  have w808111 : w858269.map ((↑) : ℝ → ℂ) * w669257.map (↑) = 1 := by
    rw [← w596019, w575353]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : w669257.map ((↑) : ℝ → ℂ) * w858269.map (↑) = 1 := by
    rw [← w596019, w228715]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : w427199 D.n ℚ, (W.w093127 A).map ((↑) : ℝ → ℂ) = w926680.w871141 A := fun A => by
    ext i j; simp [W.w093127, w926680.w871141]
  have w136683 : ((v840495 D x g : ℝ) : ℂ) = trace (θ * w926680.w871141 g⁻¹.1 * θ * w926680.w871141 g.1) := by
    rw [hθ, ← hm, ← hm, ← w596019, ← w596019, ← w596019]
    simp [v840495, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨w747348, w583709, w462446⟩ := hπ π₀ (by simp)
  have c := w019204 w808111 hBB' hB w232930 w145591 hGK a1 a2 a3 w747348 w583709 w462446
  have e : v840495 D x g = (trace (θ * w926680.w871141 g⁻¹.1 * θ * w926680.w871141 g.1)).re := by rw [← w136683, Complex.ofReal_re]
  rw [e]
  exact c

end w581521.w608183
