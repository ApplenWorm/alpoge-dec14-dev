import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M50828
import P.M27385
import P.M34245
import P.M54198
import P.M11101
import P.M64650
import P.M25697
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma w445709 {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨w316566, hε2⟩, w208376⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg w208376 hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨w316566, hε2⟩, w208376⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos w208376 hε2
    linarith

private lemma w452783 {g : ℕ} (τ₀ s : w300491 g) (ε : ℝ) :
    w237774 τ₀ ((ε : ℂ) • s) = ε • w237774 τ₀ s := by
  ext i j
  simp [w237774, w596062, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma w150984 {g : ℕ} (𝔥 : Lie g) (τ₁ : w300491 g) (t : v460876 g ℚ)
    (hN : w496948 𝔥 τ₁)
    (w159613 : ∀ᶠ τ in nhdsWithin τ₁ (v460018 𝔥 τ₁), -(toR t * w040329 τ₁).trace ≤ -(toR t * w040329 τ).trace) :
    ∀ Y ∈ w398963 𝔥, Y ∈ v034485 τ₁ → w238469 Y → (toR t * w040329 τ₁ * Y).trace = 0 := by
  intro Y w939600 w817816 w058771
  have hs₁ : τ₁ ∈ w499241 g := hN.1
  have w911673 := w083142 g τ₁ hs₁
  have h7 := w070936 g τ₁ hs₁
  have w376869 := w322059 g 𝔥 τ₁ hN
  have hcx : ContinuousOn (w040329 (g := g)) (w499241 g) := (w550940 g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y w817816 w058771
  have w099264 : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ w939600⟩
  obtain ⟨O, hO, hdisc⟩ := w911673.2.2.2.2.1
  have w964085 : co τ₁ τ₁ = 0 := w911673.2.2.1
  have w581288 : (0 : w300491 g) ∈ w739387 τ₁ := by
    have := (w911673.1 τ₁ hs₁).1
    rwa [w964085] at this
  have w315145 : w840275 τ₁ 0 = τ₁ := by
    have := (w911673.1 τ₁ hs₁).2
    rwa [w964085] at this
  set p : ℝ → w300491 g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have w194255 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ w739387 τ₁ := by
    have w121756 : (0 : w300491 g) ∈ O := by
      rw [hdisc] at w581288
      exact w581288.1
    have w000881 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds w121756)
    filter_upwards [w000881] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have w167635 : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (w739387 τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, w194255⟩
  have hγ : Filter.Tendsto (fun ε => w840275 τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((w911673.2.2.2.2.2.2 0 w581288).tendsto).comp w167635
    rwa [w315145] at this
  have w040768 : ∀ᶠ ε in nhds (0 : ℝ), w840275 τ₁ (p ε) ∈ v460018 𝔥 τ₁ := by
    filter_upwards [w194255] with ε hε
    have hsg := (w911673.2.1 _ hε).1
    refine (w376869 _ hsg).2 ?_
    rw [(w911673.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ w099264
  have w919446 : ∀ᶠ ε in nhds (0 : ℝ), w840275 τ₁ (p ε) ∈ w499241 g := by
    filter_upwards [w194255] with ε hε
    exact (w911673.2.1 _ hε).1
  have w000881 := (tendsto_nhdsWithin_iff.2 ⟨hγ, w040768⟩).eventually w159613
  have w513829 : Filter.Tendsto (fun ε => w040329 (w840275 τ₁ (p ε))) (nhds 0) (nhds (w040329 τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, w919446⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * w040329 τ₁ - w040329 (w840275 τ₁ (p ε)) * Y)).trace with w281082
  have w568790 : Continuous fun M : v460876 g ℝ => (toR t * (Y * w040329 τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * w040329 τ₁ - w040329 τ₁ * Y)).trace)) :=
    (w568790.tendsto _).comp w513829
  have w036682 : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [w194255, w000881] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, w452783, hsY] at hc
    set w335314 := w040329 (w840275 τ₁ ((ε : ℂ) • s)) with w041167
    have h' : w335314 + ε • (w335314 * Y) = w040329 τ₁ + ε • (Y * w040329 τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * w335314 = toR t * w040329 τ₁ + ε • (toR t * (Y * w040329 τ₁ - w335314 * Y)) := by
      have : w335314 = w040329 τ₁ + ε • (Y * w040329 τ₁ - w335314 * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have w592256 : (toR t * w335314).trace = (toR t * w040329 τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * w040329 τ₁).trace ≤ -(toR t * w335314).trace := hm
    linarith
  have hL := w445709 hG w036682
  have hanti : w040329 τ₁ * Y + Y * w040329 τ₁ = 0 := by
    simpa [v034485] using w817816
  have w033702 : Y * w040329 τ₁ = -(w040329 τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [w033702, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma w200710 {g : ℕ} {J M : v460876 g ℝ} (w513829 : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, w513829, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma w868547 {g : ℕ} {A : v460876 g ℚ} (h : w238469 A) :
    w238469 (A.map (Rat.cast : ℚ → ℝ)) := by
  have w513829 : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold w238469
  rw [w513829, ← Matrix.transpose_map]
  exact this

private lemma w976864 {g : ℕ} {𝔥 : Lie g} (h : w522554 𝔥) {Y : v460876 g ℝ}
    (hY : Y ∈ w398963 𝔥) : w238469 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact w868547 (h A hA)
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold w238469 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma w245687 {g : ℕ} {𝔥 : Lie g} {τ : w300491 g} (hN : w496948 𝔥 τ) {Y : v460876 g ℝ}
    (hY : Y ∈ w398963 𝔥) : w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma w428315 {g : ℕ} {τ : w300491 g} {Y : v460876 g ℝ} :
    Y ∈ v034485 τ ↔ w040329 τ * Y + Y * w040329 τ = 0 := by
  simp [v034485, LinearMap.mem_ker]

private lemma w965377 {g : ℕ} (𝔥 : Lie g) (τ₁ : w300491 g) (t : v460876 g ℚ)
    (hN : w496948 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ w398963 𝔥, Y ∈ v034485 τ₁ → w238469 Y → (toR t * w040329 τ₁ * Y).trace = 0) :
    w040329 τ₁ * toR t = toR t * w040329 τ₁ := by
  have w303204 : w040329 τ₁ * w040329 τ₁ = -1 := ((w550940 g).1 τ₁ hN.1).1
  have h1 : w040329 τ₁ * w040329 τ₁ + 1 = 0 := by rw [w303204]; simp
  have h5 := w085930 g 𝔥 τ₁ hN
  have hT : toR t ∈ w398963 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ v034485 τ₁ ↔ w040329 τ₁ * Z + Z * w040329 τ₁ = 0 := fun Z => w428315
  set J := w040329 τ₁ with w094489
  set T := toR t with w954161
  set P := T + J * T * J with w799076
  set K := T - J * T * J with w423438
  have hP : P ∈ w398963 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [w799076]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have w439717 : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [w423438]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with w880091
  have hQ : Q ∈ w398963 𝔥 := w245687 hN hP
  have w686241 : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [w880091]; noncomm_ring
    rw [h1] at e
    simpa using e
  have w307765 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z w512847 => ?_
    set w417379 := Z + J * Z * J with w253622
    set w493300 := Z - J * Z * J with w806963
    have w548272 : w417379 ∈ w398963 𝔥 := add_mem w512847 (h5.1 Z w512847)
    have w497252 : J * w417379 + w417379 * J = 0 := by
      have e : J * w417379 + w417379 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [w253622]; noncomm_ring
      rw [h1] at e
      simpa using e
    have w837225 : J * w493300 - w493300 * J = 0 := by
      have e : J * w493300 - w493300 * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [w806963]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc w417379 w548272 ((hanti w417379).2 w497252) (w976864 hN.2.1 w548272)
    have w350798 : (K * J * w417379).trace = 0 := by
      refine w200710 w303204 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * w417379) + K * J * w417379 * J = (J * K - K * J) * J * w417379 + K * J * (J * w417379 + w417379 * J) := by
        noncomm_ring
      rw [e, w439717, w497252]
      simp
    have w305288 : (Q * w493300).trace = 0 := by
      refine w200710 w303204 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * w493300) + Q * w493300 * J = (J * Q + Q * J) * w493300 - Q * (J * w493300 - w493300 * J) := by
        noncomm_ring
      rw [e, w686241, w837225]
      simp
    have w509811 : (P * J * w417379).trace = 0 := by
      have e : P * J * w417379 = (2 : ℝ) • (T * J * w417379) - K * J * w417379 := by
        rw [w799076, w423438]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', w350798]
      simp
    have hQp : (Q * w417379).trace = 0 := by
      have e : Q * w417379 = -((2 : ℝ) • (P * J * w417379)) := by
        rw [w880091, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, w509811]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * w417379 + Q * w493300 := by
      rw [w253622, w806963, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, w305288] at this
    simpa using this
  have hP0 : P = 0 := by
    have w770602 : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [w880091, two_smul]; noncomm_ring
    rw [w307765, h1, w770602] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [w799076]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma w345522 {g : ℕ} (J₀ : v460876 g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ w499241 g, ∀ t : v460876 g ℚ, w238469 t → (w040329 τ₁, toR t) ∈ V →
      w040329 τ₁ * toR t = toR t * w040329 τ₁ → w296332 τ₁ := by
  let _ : NormedRing (v460876 g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (v460876 g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ w552858 => ?_⟩
  set J := w040329 τ₁ with w094489
  set T := toR t with w954161
  set B := toR A with w332491
  have w303204 : J * J = -1 := ((w550940 g).1 τ₁ hτ₁).1
  have w618193 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, w552858]
  set P := B + J * B * J with w799076
  set E := J * (J - T) with w730890
  have w397606 : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [w618193]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have w790002 : P * T = T * P := by
    rw [w799076, add_mul, mul_add, w618193, w397606]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [w799076]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [w303204]; noncomm_ring
      _ = -(P * J) := by rw [w799076]; noncomm_ring
  have w036682 : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [w730890]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← w790002]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [w303204, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [w036682, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have w773064 : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 w773064
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [w799076]; noncomm_ring
      _ = J * B - B * J := by rw [w303204]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma w840264 {g : ℕ} {𝔥 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔥 τ₀)
    (U : Set (w300491 g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (w300491 g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ v460018 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (v460018 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (w300491 g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (w300491 g) := Matrix.normedSpace
  have _ : ProperSpace (w300491 g) := FiniteDimensional.proper ℂ (w300491 g)
  have hs₀ : τ₀ ∈ w499241 g := hN.1
  obtain ⟨w734129, w036863, w964085, -, ⟨O, hO, hdisc⟩, w812574, w047884⟩ := w083142 g τ₀ hs₀
  have w099264 : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ w237774 τ₀ s ∈ w398963 𝔥 :=
    ((w070936 g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ w499241 g, τ ∈ v460018 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := w322059 g 𝔥 τ₀ hN
  have w581288 : (0 : w300491 g) ∈ w739387 τ₀ := w964085 ▸ (w734129 τ₀ hs₀).1
  have w315145 : w840275 τ₀ 0 = τ₀ := by
    have := (w734129 τ₀ hs₀).2
    rwa [w964085] at this
  have w614219 : (0 : w300491 g) ∈ O := by
    rw [hdisc] at w581288
    exact w581288.1
  obtain ⟨ε₁, hε₁, w551777⟩ := Metric.isOpen_iff.1 hO 0 w614219
  have hpre : w840275 τ₀ ⁻¹' U ∈ nhdsWithin (0 : w300491 g) (w739387 τ₀) :=
    (w047884 0 w581288).preimage_mem_nhdsWithin (w315145.symm ▸ hU)
  obtain ⟨ε₂, hε₂, w110305⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (w300491 g) := (slice 𝔥 τ₀ : Set (w300491 g)) ∩ Metric.closedBall 0 r with hS
  have w227116 : S ⊆ w739387 τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨w551777 ?_, ((w099264 s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (w300491 g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have w825584 : (slice 𝔥 τ₀ : Set (w300491 g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have w280606 : IsCompact ((slice 𝔥 τ₀ : Set (w300491 g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨w840275 τ₀ '' S, w840275 τ₀ '' ((slice 𝔥 τ₀ : Set (w300491 g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (w047884.mono w227116),
    w280606.image_of_continuousOn (w047884.mono (w825584.trans w227116)), ?_, ?_,
    Set.image_mono w825584, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, w315145⟩
  · rintro ⟨s, hs, hseq⟩
    have w361782 := w227116 (w825584 hs)
    have h1 : co τ₀ (w840275 τ₀ s) = s := (w036863 s w361782).2.1
    rw [hseq, w964085] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have w361782 := w227116 hs
    obtain ⟨w297726, hcs, -⟩ := w036863 s w361782
    refine ⟨w110305 ⟨?_, w361782⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ w297726, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have w361782 := w227116 hs
    obtain ⟨w297726, hcs, -⟩ := w036863 s w361782
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have w351557 : ContinuousWithinAt (co τ₀) (w499241 g) (w840275 τ₀ s) := w812574 _ w297726
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (w840275 τ₀ s) (w499241 g) :=
      w351557.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have w455385 : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (w840275 τ₀ s) (v460018 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem w455385 self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (w734129 τ' hw.1).2⟩

private lemma w294925 {g : ℕ} (K : Set (w300491 g)) (hK : IsCompact K)
    (hKs : K ⊆ w499241 g) (J₀ : v460876 g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * w040329 τ).trace - (J₀ * w040329 τ).trace| < ε := by
  have hC : IsCompact (w040329 '' K) :=
    hK.image_of_continuousOn ((w550940 g).2.2.1.mono hKs)
  have hP : ∀ M ∈ w040329 '' K, ∀ᶠ z : v460876 g ℝ × v460876 g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : v460876 g ℝ × v460876 g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (w040329 τ) ⟨τ, hτ, rfl⟩

theorem w131263 : w406020 := by
  intro g 𝔥 τ₀ hA
  have w206190 := (w764068 g τ₀).2.1 𝔥 hA
  have hN₀ : w496948 𝔥 τ₀ := w206190.1
  rw [w206190.2.1]
  have w004267 := w504161 g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ w499241 g := hA.1
  have hcont : ContinuousOn (w040329 (g := g)) (w499241 g) := (w550940 g).2.2.1
  have hsq : ∀ τ ∈ w499241 g, w040329 τ * w040329 τ = -1 := fun τ hτ => ((w550940 g).1 τ hτ).1
  have w194377 : -(w040329 τ₀ * w040329 τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, w624850⟩ := w345522 (w040329 τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : w040329 ⁻¹' W₁ ∈ nhdsWithin τ₀ (w499241 g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, w255742, w041482⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, w568765, w948610, hBK, hKU, w025541⟩ :=
    w840264 hN₀ (U ∩ U₁) (Filter.inter_mem hU w255742)
  have hKs : K ⊆ w499241 g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : v460876 g ℝ, Continuous fun N : v460876 g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, w887109⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(w040329 τ₀ * w040329 τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨w683657, w843468, w159613⟩ :=
        hB.exists_isMinOn h ((hf (w040329 τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have w713276 : w683657 ≠ τ₀ := fun h => w948610 (h ▸ w843468)
      have hlt := v415492.w920416 τ₀ w683657 hs₀ (hKs (hBK w843468)) w713276
      refine ⟨-(w040329 τ₀ * w040329 w683657).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 w159613 τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := w294925 K hK hKs (w040329 τ₀) (δ / 2) (by linarith)
  have w005232 := ((w495906 g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at w005232
  obtain ⟨t', ⟨w745764, hW₂'⟩, t, ht, rfl⟩ := w005232 _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, w269667, w159613⟩ :=
    hK.exists_isMinOn ⟨τ₀, w568765⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have w855199 : ∀ τ ∈ K, -(toR t * w040329 τ₁).trace ≤ -(toR t * w040329 τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 w159613 τ hτ
  have w789945 : τ₁ ∉ B := by
    intro hb
    have h1 := w855199 τ₀ w568765
    have h2 := abs_lt.1 (w745764 τ₁ w269667)
    have h3 := abs_lt.1 (w745764 τ₀ w568765)
    have h4 := w887109 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have w705239 : τ₁ ∈ v460018 𝔥 τ₀ := (hKU w269667).2
  have hs₁ : τ₁ ∈ w499241 g := w705239.1
  obtain ⟨hN₁, w107839, -⟩ := w004267.2.1 τ₁ w705239
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (v460018 𝔥 τ₁),
      -(toR t * w040329 τ₁).trace ≤ -(toR t * w040329 τ).trace := by
    rw [w107839]
    exact Filter.mem_of_superset (w025541 τ₁ ⟨w269667, w789945⟩) fun τ hτ => w855199 τ hτ
  have hcomm := w965377 𝔥 τ₁ t hN₁ ht
    (w150984 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU w269667).1.1, w705239,
    w624850 τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨w041482 ⟨(hKU w269667).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end w810138
