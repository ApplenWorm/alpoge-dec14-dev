module
public import P.M87540
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w088508
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w995259

theorem w272998 {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : w909024 b q s = w909024 b q t) : ι s = ι t := by
  have h0 : w909024 b q (s - t) = 0 := by
    rw [← w011221, map_sub, w011221, w011221, h, sub_self]
  rw [w830384] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem w872297 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {N : ℕ} (h : K.v886155 N) :
    w147085 p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.w654594
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.w509209])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have w813904 : (100 : ℝ) ≤ g.β * w465045 := by nlinarith [K.w509209]
  have w715732 : (100 : ℝ) ^ 3 ≤ (g.β * w465045) ^ 3 := pow_le_pow_left₀ (by norm_num) w813904 3
  obtain ⟨k, hk⟩ := K.w329261
  have w532320 : k ≠ 0 := by
    rintro rfl
    have := K.w950682
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have w294011 : w147085 p ∣ K.Γ := hk ▸ dvd_pow_self _ w532320
  exact w294011.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem w205019 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {N : ℕ} (h : K.v886155 N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := w872297 K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (w575112 p.1.ι)

end w995259

open w995259 in
theorem w006417 {c cF : ℕ} {w : w178017 L} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (w910240 : ∀ α, K.v886155 (N α)) (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (w525081 : ℕ) [NeZero w525081]
    (X : w131897 → w778835 w.D (N α₀)) (Y : w131897 → w778835 w.D w525081) (w451763 : K.v886155 w525081)
    (hU : w369767 (fun o => ((fun α : {α // α ≠ α₀} => w046264 α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (w800729 : w046264 α₀ = w.w425505 1 X (fun o => u * w.w623945 1 Y o)) :
    w369767 (fun o α => w046264 α o) ∧
      Indep (w487558 p (w046264 α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => w046264 α o)) := by
  set W : w131897 → ((α : {α // α ≠ α₀}) → w778835 w.D (N α)) := fun o α => w046264 α o
  set b := w.v072991 1
  have hW := (w250976.1 hU).1
  have w503424 : w369767 (v908891 X (v908891 W Y)) := by
    have := w063112.w523873 hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have w279874 : w369767 (v908891 Y (v908891 X W)) := by
    have := w063112.w523873 hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨w815779, -, w598021⟩ := w250976.1 w503424
  obtain ⟨w388665, -, w413901⟩ := w250976.1 w279874
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨w161208, w467514⟩ := Indep.w381272 w815779 w598021
      (fun z => Equiv.addRight (w909024 b (N α₀) (u * w136914 b z.2)))
    have w262360 : w046264 α₀ = fun ω => (Equiv.addRight (w909024 b (N α₀) (u * w136914 b (Y ω)))) (X ω) := by
      rw [w800729]; rfl
    rw [← w262360] at w161208 w467514
    have w676101 : Indep (w046264 α₀) W := Indep.mono w467514 (w063112.w656511 _) (w063112.w918754 _ _)
    have hP : w369767 (v908891 (w046264 α₀) W) := w250976.2 ⟨w161208, hW, w676101⟩
    have := w063112.w523873 hP (Equiv.piSplitAt α₀ (fun α => w778835 w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have w224487 : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := w575112 p.1.ι
    have w713276 : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at w224487
      exact p.1.P.2.ne_zero w224487
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal w713276
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have w441061 : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have w707584 := w441061 (w205019 K w451763)
    have w802510 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have w081924 : ∀ y y' : w778835 w.D w525081, ρ u * ρ (w136914 b (y + y')) = ρ u * ρ (w136914 b y) + ρ u * ρ (w136914 b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact w272998 b ρ w707584 (by rw [w147857, w575385, w147857, w147857])
    let f : w778835 w.D w525081 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (w136914 b y)) w081924
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ w802510)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨w909024 b w525081 t, ?_⟩
      show ρ u * ρ (w136914 b (w909024 b w525081 t)) = r
      rw [← hs]
      show ρ u * ρ (w136914 b (w909024 b w525081 t)) = ρ u * ρ t
      rw [w272998 b ρ w707584 (w147857 b (w909024 b w525081 t))]
    have w904687 : w369767 (fun o => f (Y o)) := w369767.comp w388665 (w904530 f hf)
    have w952469 : Indep (fun o => f (Y o)) (v908891 X W) :=
      Indep.mono w413901 (fun ω ω' h => by simp only [h]) (w063112.w656511 _)
    obtain ⟨-, w222497⟩ := Indep.w381272 w904687 w952469 (fun z => Equiv.addLeft (ρ (w136914 b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* w637941 p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have w595136 := w205019 K (w910240 α₀)
    have w005232 : ∀ ω, w487558 p (w046264 α₀) ω = ῑ ((Equiv.addLeft (ρ (w136914 b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : w487558 p (w046264 α₀) ω = p.1.ι (w136914 b (X ω + w909024 b (N α₀) (u * w136914 b (Y ω)))) := by
        simp only [w487558, w800729]; rfl
      rw [h1, w272998 b p.1.ι w595136 (s := w136914 b (X ω + w909024 b (N α₀) (u * w136914 b (Y ω))))
        (t := w136914 b (X ω) + u * w136914 b (Y ω)) (by rw [w147857, w575385, w147857])]
      show _ = ῑ (ρ (w136914 b (X ω)) + ρ u * ρ (w136914 b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono w222497 (fun ω ω' h => by rw [w005232 ω, w005232 ω', h]) (w063112.w656511 _)

end w883580.Field.v690086.w993584.w088508
