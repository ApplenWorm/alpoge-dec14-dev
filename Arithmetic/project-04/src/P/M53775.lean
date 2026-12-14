import P.M05259
import P.M28784

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Cone
open v746865
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem w557297 (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem w762877 {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (w001722 : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (w001722 hx) h2 h

private theorem w203426 {c ζ : v506607 n} {r : ℝ} (h : ζ ∈ ball c r) :
    w142498 ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc w142498 ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem w266337 {U : w166840 X n} {T : v930162 X n} (hT : T.w892331 U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.v202846 := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem w728455 {S G2 w153466 w790377 B K : ℝ} (hS : 0 ≤ S) (w513829 : 0 < w153466) (hB : 0 ≤ B)
    (w718680 : G2 * w153466 ≤ B * w790377) (hj : S * w790377 ≤ K * w153466) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ w513829
  calc S * G2 * w153466 = S * (G2 * w153466) := by ring
    _ ≤ S * (B * w790377) := mul_le_mul_of_nonneg_left w718680 hS
    _ = B * (S * w790377) := by ring
    _ ≤ B * (K * w153466) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * w153466 := by ring

private theorem w388568 {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have w462571 : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem w121848 (w727006 : v602443) {U V : w166840 X n} {J : X → ℂ} (hU : U.w712291)
    (hV : U.w575226 V J) (w532567 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (w839725 : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.v296260 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.v296260 (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := w727006.change n X U V J hU hV
  obtain ⟨-, -, -, w749115, -⟩ := hcov X id 1 (w557297 U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have w365541 : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext w365541
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.v296260 h = U.v296260 (fun z => ‖J z‖ₑ ^ 2 * h z) := w749115 h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (v506607 n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 w532567
  unfold w166840.v296260
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [w839725 x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem w218450 {V : w166840 X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, v728589 s x ≤ A * Real.exp (k * φ x))
    (w216390 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + w142498 (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.v296260 (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.v296260 (fun x => ‖F x‖ₑ ^ 2 * V.v434556 s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have w167635 : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.v434556 s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + w142498 (V.p x) := by unfold w142498; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have w920755 : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + w142498 (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (w216390 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with w677583
    have hS : 0 ≤ S := by positivity
    by_cases w579418 : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [w579418, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) w579418
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply w579418
        have : S * (1 + w142498 (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using w920755
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply w579418; rw [h]; simp
    unfold w166840.v434556
    set q := v728589 s x with w072005
    have w190203 : 0 ≤ q := by simp only [q, v728589, w142498]; positivity
    rcases w190203.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have w354342 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow w190203 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg w190203, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have w801643 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + w142498 (V.p x)) ^ (n + 1))⁻¹ := by
      have w291740 : 0 < (1 + w142498 (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ w291740, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + w142498 (V.p x)) ^ (n + 1)
            = S * (1 + w142498 (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right w920755 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + w142498 (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold w166840.v296260
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => w167635 x x.2.1

private theorem w516772 (bound : w991409) {U : w166840 X n} {T : v930162 X n} {φ : X → ℝ}
    (hU : U.w712291) (hT : T.w892331 U) (hφ : ContinuousOn φ U.Ω) (hP : T.v137734 φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.w750543 g →
      U.v296260 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, w819175, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg w749115 x hx hb hι
  have w586931 : v185148 (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [v185148, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have w724196 : v185148 (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [w586931]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have w800729 := hT.2.2
  have w291618 : (T.V.pull id).w166675 (v185148 (T.V.p x) (fun _ => T.r) ∩ T.v202846) T.ι := by
    refine ⟨?_, w800729.2.1.mono inter_subset_right, fun ξ hξ => w800729.2.2 ξ hξ.2⟩
    rw [w586931]
    exact isOpen_ball.inter w800729.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (w557297 U) hg w749115 (fun _ => hr)
    (w266337 hT hx hb) w724196 w291618 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem w888724 (w727006 : v602443) (point : w558446) (common : w677248)
    (bound : w991409) {d N c : ℕ} {U : w166840 X n} {y : X → v506607 d} {κ : X → ℝ} {T : Fin N → v930162 X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.w712291) (hA : w731189 U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).v137734 (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.v832321 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.w750543 f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        v728589 s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).w892331 U := hA.covers.1
  have w879032 : ∀ γ, U.w575226 (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, w976298, -⟩ := (w879032 γ).2.2.1
    rw [w976298] at hx
    exact hx.1
  obtain ⟨w532567, -, w692779⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU w879032
  have w483876 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := w692779 X id 1 (w557297 U)
  obtain ⟨w631699, w431674⟩ := point n
  choose w779472 hCs using fun i => (hs i).2.2
  choose w686899 w222260 using hA.w045661
  choose w151962 w436837 using fun γ => hA.w354158 γ
  choose w773707 w303194 using hA.jacobian
  choose w058913 w109400 w033900 using fun γ => w516772 bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |w779472 i| with w948971
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |w631699| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |w686899 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with w387434
  have w140021 : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', w058913 γ' * M₀ * |w773707 γ γ'| with w134855
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (w109400 γ') w140021) (abs_nonneg _)
  set H : ℝ := ∑ γ, |w151962 γ| with w736681
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with w423438
  refine ⟨K * D, fun x₀ hx₀ w264725 => ?_⟩
  have w190203 : 0 ≤ v728589 s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases w190203.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, w721463, w990036⟩ := hA.covers.2 x₀ hx₀ w264725
  have w342418 : x₀ ∈ (T γ).V.Ω := w264725 γ
  have w649953 : (T γ).V.w169128 := (w879032 γ).1
  obtain ⟨-, -, -, hcov⟩ := w727006.change n X U (T γ).V (T γ).J hU (w879032 γ)
  obtain ⟨-, w903666, -, -, w773216⟩ := hcov X id 1 (w557297 U)
  have w041322 : ∀ f, U.w750543 f → (T γ).V.w750543 f := fun f hf => w903666 f hf
  obtain ⟨F, hF, w203289, -, w857705⟩ := w431674 X (T γ).V (Fin r) s (k : ℝ)⁻¹ w649953
    (fun i => w041322 _ (hs i).1) (by positivity) x₀ w342418 hq
  set t : ℝ := v728589 s x₀ ^ (k : ℝ)⁻¹ with w709570
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with w281082
  have w194465 : (T γ).V.w750543 (σ γ) := w041322 _ (hA.w499379 γ)
  have w478201 : (T γ).V.w750543 G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((w194465 O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have w127074 : ∀ x ∈ (T γ).V.Ω, v728589 s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [w948971, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + w142498 ((T γ).V.p x)) ≤ |w686899 γ| * Real.exp (c * U.α x) :=
    fun x hx => (w222260 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have w566820 : (T γ).V.v296260 (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have w921895 : 0 < A := lt_of_le_of_ne w671926 fun h0 => by
      have := w127074 x₀ w342418
      rw [← h0, zero_mul] at this
      linarith
    refine (w218450 s (σ γ) F (Λ) _ U.α hk w921895 (abs_nonneg _) ht (fun x => rfl) w127074 hpV).trans ?_
    refine (mul_le_mul' le_rfl w857705).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have w654061 : 1 + w142498 ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := w203426 w721463
      linarith
    have w710418 : t * v728589 s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [w709570, Real.rpow_neg w190203, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |w686899 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (w631699 * (1 + w142498 ((T γ).V.p x₀)) ^ n * v728589 s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * v728589 s x₀ ^ (-(k : ℝ)⁻¹)) * (w631699 * (1 + w142498 ((T γ).V.p x₀)) ^ n * |w686899 γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|w631699| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |w686899 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [w710418, one_mul, one_mul]
          have w143865 : 0 ≤ w142498 ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : w631699 * (1 + w142498 ((T γ).V.p x₀)) ^ n ≤ |w631699| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) w654061 n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |w686899 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, w387434]
          exact Finset.single_le_sum (f := fun γ => |w631699| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |w686899 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have w767837 : ContinuousOn G (T γ).V.Ω := (w727006.w793227 n X (T γ).V w649953).2.2.2.2.2.1 G w478201
  have w967592 : ContinuousOn (σ γ) (T γ).V.Ω := (w727006.w793227 n X (T γ).V w649953).2.2.2.2.2.1 _ w194465
  have w082127 : G ∈ (T γ).V.v179057 (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨w478201, fun x hx => by simp [w281082, hF.2.1 x hx], lt_of_le_of_lt w566820 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := w773216 _ hc₁
  obtain ⟨g, hg, w839725⟩ := hadj G w082127
  have w930303 : U.v296260 (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (w121848 w727006 hU (w879032 γ) ?_ w767837 (hc₁.mono (hVU γ)) w839725) w566820
    refine measure_mono_null (image_mono ?_) w532567
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with w240922
  have w247508 : (T γ).V.w750543 f₁ := fun O τ hτ => ((w194465 O τ hτ).pow _).mul (w478201 O τ hτ)
  have w743799 : ContinuousOn f₁ (T γ).V.Ω := (w967592.pow c).mul w767837
  have w032733 : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, w709699⟩
    obtain ⟨γ', hxb, w479046⟩ := hA.covers.2 x hxU w709699
    have w718680 := w033900 γ' g (Real.toNNReal M₀) hg.1 w930303 x (w709699 γ') hxb w479046
    rw [Real.coe_toNNReal _ w140021] at w718680
    have hj := w303194 γ γ' _ (w266337 (hon γ') (w709699 γ') hxb) x (w709699 γ) w479046.symm
    have w513829 : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (w879032 γ).2.2.2.2.2.1 x (w709699 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := w839725 x (w709699 γ)
    have key := w728455 (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) w513829
      (mul_nonneg (mul_nonneg (w109400 γ') w140021) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at w718680; exact w718680) hj
    have w150962 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [w240922, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have w220495 : w058913 γ' * M₀ * |w773707 γ γ'| ≤ D := by
      rw [w134855]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', w058913 γ' * M₀ * |w773707 γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (w109400 γ') w140021) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => w058913 γ' * M₀ * |w773707 γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (w109400 γ') w140021) (abs_nonneg _)) (Finset.mem_univ γ')
    have w354342 : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [w150962]
    refine key.trans ?_
    calc w058913 γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (w773707 γ γ' * Real.exp (c * U.α x))
        = (w058913 γ' * M₀ * w773707 γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [w354342]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ w220495) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (w109400 γ') w140021)

  have w986592 := w762877 w743799 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans w483876) w032733
  have w442164 : f₁ ∈ (T γ).V.v832321 (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨w247508, fun x hx => by simp [w240922, w281082, hF.2.1 x hx], D, w986592⟩
  obtain ⟨-, hbdd, -, -⟩ := w773216 _ hc₂
  obtain ⟨fU, hfU, w866369⟩ := hbdd f₁ w442164
  have w070999 : ContinuousOn fU U.Ω := (w727006.w793227 n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have w395891 := w762877 w070999 hc₂ (fun x hx => hx.1) w483876 fun x hx => by
    rw [w866369 (hx.2 γ)]
    exact w032733 x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w395891 x hx) hK
  · have w502949 := w266337 (hon γ) w342418 w721463
    obtain ⟨w732630, hH⟩ := w436837 γ _ w502949
    simp only [Function.comp_apply, w990036] at w732630 hH
    have w014067 : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |w151962 γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have w107972 : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [w866369 w342418, w240922, w281082]
      simp only [w203289, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, w107972]
    exact w388568 w732630 w014067 ht

theorem w822310 : w539815 := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have w727006 := h.w727006
  have mod := w727006.w998366 n X U hU.1
  have hα : U.w026923 U.α := mod.2.2.2.2.2.2.1
  have w123776 : ∀ m : ℕ, U.w021741 (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (w123776 m)).1
  have hPα : ∀ γ, (T γ).v137734 U.α := by
    intro γ
    obtain ⟨hch, -, w291618⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.w354158 γ⟩
    exact ((w727006.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (w557297 U)).2.1 _ (hA.w499379 γ) _ _ w291618
  have w300189 : ∀ (m : ℕ) γ, (T γ).v137734 (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := w888724 w727006 h.point h.common h.w793227 hU hA (hcont _) (w300189 _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).w892331 U := hA.covers.1
  obtain ⟨-, -, w692779⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have w483876 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := w692779 X id 1 (w557297 U)
  have w890153 : ∀ i, ContinuousOn (s i) U.Ω := fun i => (w727006.w793227 n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have w882616 : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (v728589 s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((w890153 i).norm.pow 2)
  have hG : ContinuousOn (fun x => v728589 s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul w882616).rexp
  exact h.limit n X U _ _ _ C hU.1 (w123776 _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, w483876 hx₀⟩

end w439130.w705092.Cone
