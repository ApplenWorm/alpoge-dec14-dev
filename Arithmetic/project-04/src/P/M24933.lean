import P.M05259
import P.M28784

noncomputable section

open Set Metric Filter Topology

namespace w439130.w705092.Cone
open v746865
open w772194 (v506607)

variable {X : Type} {n : ℕ}

private lemma w921628 (T : v930162 X n) {φ φ' : X → ℝ} {l l' : v506607 n → ℂ} (e : ℤ) (h : T.v472058 φ l)
    (h' : T.v472058 φ' l') : T.v472058 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |(e : ℝ)| * C', fun ζ hζ => ?_⟩
  obtain ⟨hl, hb⟩ := hC ζ hζ
  obtain ⟨hl', hb'⟩ := hC' ζ hζ
  refine ⟨mul_ne_zero hl (zpow_ne_zero e hl'), ?_⟩
  have hn : ‖l ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  have hn' : ‖l' ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl')
  have w462571 : (‖l' ζ‖ ^ e) ^ 2 = (‖l' ζ‖ ^ 2) ^ e := by
    rw [← zpow_natCast, ← zpow_natCast (‖l' ζ‖) 2, ← zpow_mul, ← zpow_mul, mul_comm]
  have w463900 : Real.log (‖l ζ * l' ζ ^ e‖ ^ 2) = Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2) := by
    rw [norm_mul, norm_zpow, mul_pow, w462571, Real.log_mul hn (zpow_ne_zero e hn'), Real.log_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w463900]
  calc |φ (T.ι ζ) + e * φ' (T.ι ζ) - (Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2))|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + e * (φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2))| := by ring_nf
    _ ≤ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| + |(e : ℝ)| * |φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |(e : ℝ)| * C' := by gcongr

private lemma v844402 (T : v930162 X n) : T.v137734 0 :=
  ⟨fun _ => 1, differentiableOn_const 1, 0, fun _ _ => ⟨one_ne_zero, by simp⟩⟩

private lemma w696551 (T : v930162 X n) {φ φ' : X → ℝ} (e : ℤ) (h : T.v137734 φ)
    (h' : T.v137734 φ') : T.v137734 (φ + (e : ℝ) • φ') := by
  obtain ⟨l, hd, hl⟩ := h
  obtain ⟨l', hd', hl'⟩ := h'
  refine ⟨fun ζ => l ζ * l' ζ ^ e, hd.mul (hd'.zpow (Or.inl fun ζ hζ => ?_)), w921628 T e hl hl'⟩
  obtain ⟨C, hC⟩ := hl'
  exact (hC ζ hζ).1

private lemma w986747 [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := fun x _ => by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.prodUnique _ _).symm, fun _ => rfl⟩

private lemma w187329 {U : w166840 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (k : ℕ) :
    U.Le ((k : ℝ) • φ) ((k : ℝ) • φ') := by
  obtain ⟨D, hD⟩ := h
  refine ⟨k * D, fun x hx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hD x hx, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [TopologicalSpace X]

private lemma w482138 {U : w166840 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') : U.v832321 φ ⊆ U.v832321 φ' := by
  obtain ⟨D, hD⟩ := h
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, C * Real.exp D, fun x hx => ?_⟩
  have w819175 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((by positivity : (0 : ℝ) ≤ ‖f x‖ ^ 2).trans (hC x hx))
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ C * Real.exp (φ' x + D) := by gcongr; exact hD x hx
    _ = C * Real.exp D * Real.exp (φ' x) := by rw [Real.exp_add]; ring

private lemma w394246 {U : w166840 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (hφ : U.w618655 φ) : U.w618655 φ' := by
  obtain ⟨k, hk, f, hf, w029106⟩ := hφ
  exact ⟨k, hk, f, w482138 (w187329 h k) hf, w029106⟩

private lemma w762267 {U : w166840 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {σ : ℂ → X}
    {a : ℝ} (hσ : U.w650034 σ) (ho : w253765 σ φ' a) : w253765 σ φ a := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨c, hc⟩ := ho
  refine ⟨c + |D| + |D'|, ?_⟩
  filter_upwards [hc, hσ.1] with s hs hs'
  have h1 := hD _ hs'.2
  have h2 := hD' _ hs'.2
  rw [abs_le] at hs ⊢
  obtain ⟨hs1, w344415⟩ := hs
  constructor <;> linarith [le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

private lemma w082412 {U : w166840 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {A : v298554 X}
    (hA : A.v225917 U φ) : A.v225917 U φ' :=
  fun σ a hσ ho => hA σ a hσ (w762267 h h' hσ ho)

private lemma w068008 (common : w677248) {U : w166840 X n} {φ φ' : X → ℝ} {N : ℕ} {T : Fin N → v930162 X n}
    (hU : U.w712291) (hT : v665085 U T) (hφ : ContinuousOn φ U.Ω) (hφ' : ContinuousOn φ' U.Ω)
    (h : ∀ γ, ∃ l, (T γ).v472058 φ l ∧ (T γ).v472058 φ' l) : U.Le φ φ' := by
  choose l hl hl' using h
  choose C hC using hl
  choose C' hC' using hl'
  set D := ∑ γ, (|C γ| + |C' γ|) with w134855
  have w998640 : ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → φ x - φ' x ≤ D := by
    intro x hx hxV
    obtain ⟨γ, hball, hι⟩ := hT.2 x hx hxV
    have w408410 := hT.1 γ
    have hdom : (T γ).V.p x ∈ (T γ).v202846 :=
      ⟨ball_subset_ball (by linarith [w408410.2.1]) hball, w408410.1.1.2.1 x (hxV γ)⟩
    have h1 := (hC γ _ hdom).2
    have h2 := (hC' γ _ hdom).2
    rw [hι] at h1 h2
    have hγ : |C γ| + |C' γ| ≤ D :=
      Finset.single_le_sum (f := fun γ => |C γ| + |C' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ)
    rw [abs_le] at h1 h2
    linarith [le_abs_self (C γ), le_abs_self (C' γ)]
  have hcov : U.v372544 (id : X → X) 1 := ⟨w986747 _, fun x _ => by simp⟩
  have w682047 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hT.1 γ).1).2.2 X id 1 hcov
  refine ⟨D, fun x hx => ?_⟩
  have hx' : x ∈ closure {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} := w682047 hx
  have hcont : ContinuousWithinAt (fun y => φ y - φ' y) {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} x :=
    ((hφ.sub hφ') x hx).mono fun y hy => hy.1
  have hsub : (fun y => φ y - φ' y) '' {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} ⊆ Iic D := by
    rintro _ ⟨y, hy, rfl⟩
    exact w998640 y hy.1 hy.2
  have hle : φ x - φ' x ∈ Iic D := closure_minimal hsub isClosed_Iic (hcont.mem_closure_image hx')
  simp only [mem_Iic] at hle
  linarith

theorem w601627 : w866603 := fun h _ _ _ _ _ _ =>
  ⟨fun T _ _ e hl hl' => w921628 T e hl hl',
    fun T e => ⟨v844402 T, w696551 T e⟩,
    fun _ _ hU hT hφ hφ' hl => w068008 h.common hU hT hφ hφ' hl,
    fun hle => ⟨w482138 hle, w394246 hle, fun hle' _ hA => w082412 hle hle' hA⟩⟩

end w439130.w705092.Cone
