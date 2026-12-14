import Mathlib
import P.M61624
import P.M29294

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.w608183
open Matrix

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem w536158 (x : w295602 n K) : ∃ s, 0 ≤ s ∧ v080436 v s x ∧ ∀ t, 0 ≤ t → v080436 v t x → s ≤ t := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_rfl, fun i => isEmptyElim i, fun t ht _ => ht⟩
  · obtain ⟨k, hk⟩ := Finite.exists_max (fun i => v.ν (x i))
    exact ⟨v.ν (x k), v.ν.nonneg _, hk, fun t _ h => h k⟩

theorem w593182 {z : w295602 n K} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ s, 0 ≤ s → v080436 v s z → v080436 v (ε * s) z) :
    z = 0 := by
  obtain ⟨s, s0, hs, w159613⟩ := w536158 v z
  have hs0 : s = 0 := by
    have := w159613 _ (mul_nonneg hε0 s0) (h s s0 hs); nlinarith
  funext i
  have := hs i
  rw [hs0] at this
  exact v.ν.eq_zero.1 (le_antisymm this (v.ν.nonneg _))

theorem w353423 {h : w295602 n K} {π : w427199 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {y : w295602 n K} (hy : y ∈ lo L h i) : π *ᵥ y = y := by
  have key : lo L h i ≤ LinearMap.ker (π.mulVecLin - LinearMap.id) :=
    iSup₂_le fun j hj x hx => by simp [LinearMap.mem_ker, sub_eq_zero, (hπ j x hx).1 hj]
  have := key hy
  simpa [sub_eq_zero] using this

theorem w516951 {c : ℕ} {h : w295602 n K} {π : w427199 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : w873665 L c h) (x : w295602 n K) : π *ᵥ x ∈ lo L h i := by
  have key : (⊤ : Submodule K (w295602 n K)) ≤ (lo L h i).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj]; exact w759414 L h hj (w350491 L h j hy)
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem w563845 {c : ℕ} {h : w295602 n K} {π : w427199 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : w873665 L c h) (x : w295602 n K) : x - π *ᵥ x ∈ lo L (-h) (-i - 1) := by
  have key : (⊤ : Submodule K (w295602 n K)) ≤ (lo L (-h) (-i - 1)).comap (LinearMap.id - π.mulVecLin) := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj, sub_self]; exact Submodule.zero_mem _
    · rw [(hπ j y hy).2 hj, sub_zero]
      have : y ∈ wt L (-h) (-j) := by rw [w326111, neg_neg]; exact hy
      exact w759414 L (-h) (by omega) (w350491 L (-h) _ this)
  have := key (Submodule.mem_top (x := x))
  simpa using this

theorem w890432 {c : ℕ} {h : w295602 n K} {π : w427199 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : w873665 L c h) (x : w295602 n K) : π *ᵥ (π *ᵥ x) = π *ᵥ x := w353423 L hπ (w516951 L hπ hz x)

omit [CharZero K] in
theorem w541957 {π : w427199 n K} {B : ℝ} (hb : w779333 v B π) (hB : 1 ≤ B) : w779333 v B (1 - π) := by
  rw [sub_eq_add_neg]
  exact w779333.add (w791647 v w770000 hB) (fun j k => by simpa [AbsoluteValue.map_neg] using hb j k)

theorem w159916 {h : w295602 n K} {π : w427199 n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {B : ℝ} (hb : w779333 v B π) (hB : 1 ≤ B) {z : w295602 n K} (w333658 : π *ᵥ z = 0) {ρ : ℝ} (w401770 : 0 ≤ ρ) (hρ : B * ρ < 1)
    (hn : ∀ s, 0 ≤ s → v080436 v s z → ∃ y ∈ lo L h i, v080436 v (ρ * s) (z - y)) : z = 0 :=
  w593182 v (mul_nonneg (by linarith) w401770) hρ fun s s0 hs => by
    obtain ⟨y, hy, h2⟩ := hn s s0 hs
    have e : (1 - π) *ᵥ (z - y) = z := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, w333658, w353423 L hπ hy]; abel
    have := (w541957 v hb hB).v821038 h2 (by linarith) (mul_nonneg w401770 s0)
    rw [e, ← mul_assoc] at this; exact this

omit [CharZero K] in
theorem w018114 {u : w427199 n K} {δ : ℝ} (h : w779333 v δ (u - 1)) (hδ : δ ≤ 1) : w779333 v 1 u := by
  have : u = (u - 1) + 1 := by abel
  rw [this]; exact w779333.add (w791647 v h hδ) w770000

theorem w938870 {c : ℕ} {V : Submodule K (w295602 n K)} {h : w295602 n K} {r r' : ℝ} {u : GL (Fin n) K}
    (hu : w265173 L v c V h r u) (hr : r ≤ r') : w265173 L v c V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu; exact ⟨s, h1, h2, w545986 L v h3 hr⟩
end

theorem w452075 (hG : w681509) (hE : w643235) (hU : w981869) : w350316 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  obtain ⟨w110973, hCE⟩ := hE c
  obtain ⟨w685684, w768911⟩ := hU c
  refine ⟨2 * w685684 + 2 * w661683 + 2, ?_⟩
  intro n L K _ _ v b w112801 V h r Q I hz hh hV w223575 h0 w387345 w157973 hQ
  have hb := w812994 L v w112801
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * w685684 + 2 * w661683 + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) w387345
  have w471626 := w868705 n L K v b w112801 h hz hh
  obtain ⟨w690464, -, -⟩ := hCE n L K v b w112801
  have w562255 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h w223575 x hx
  obtain ⟨w837908, w551570, w254514, w307062⟩ := w471626 (Set.Iic 0)
  obtain ⟨w593982, -, w717146, w170704⟩ := hQ 0 w157973
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (w295602 n K)) :=
    { toFun := fun x => ⟨w837908 *ᵥ x.1, w725803 w562255 w551570 (w593982 x.2), w516951 L w307062 hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : w837908 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := w159916 L v w307062 w254514 (hp w661683) hx' h0 (hle w661683 (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := w717146 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have w435548 : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) w170704)).1 finj
  have w767044 : h ∈ V ⊓ lo L h 0 := ⟨w223575, w350491 L h 0 ((w521561 L).2 (by rw [w581521.L.w567354]; simp))⟩
  obtain ⟨q0, w190203⟩ := w435548 ⟨h, w767044⟩
  have w363424 : w837908 *ᵥ q0.1 = h := congrArg Subtype.val w190203
  set m := q0.1 - h with hm
  have w455733 : m ∈ V := V.sub_mem (w593982 q0.2) w223575
  have w155656 : m ∈ lo L (-h) (-1) := by
    have := w563845 L w307062 hz q0.1; rw [w363424] at this; simpa using this
  have hmb : v080436 v (b ^ (w661683 + 1) * r) m := by
    obtain ⟨s, s0, hs, w159613⟩ := w536158 v q0.1
    obtain ⟨y, hy, -, hy2⟩ := w717146 q0.1 q0.2 s s0 hs
    have w508645 : m = (1 - w837908) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, w363424, w353423 L w307062 hy, hm]; abel
    have hm1 : v080436 v (b ^ w661683 * (r * s)) m := by
      rw [w508645]; exact (w541957 v w254514 (hp w661683)).v821038 hy2 (hp0 _) (mul_nonneg h0 s0)
    have w718680 : s ≤ b := by
      have hq : v080436 v (max b (b ^ w661683 * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact v080436.add (w587134 v hh (le_max_left _ _)) (w587134 v hm1 (le_max_right _ _))
      have := w159613 _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ w661683 * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle w661683 (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine w587134 v hm1 ?_
    calc b ^ w661683 * (r * s) ≤ b ^ w661683 * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w718680 h0) (hp0 w661683)
      _ = b ^ (w661683 + 1) * r := by ring
  set w517237 := b ^ (w661683 + 1) * r with hrm
  have w150084 : 0 ≤ w517237 := mul_nonneg (hp0 _) h0
  have w521401 : ∀ k ≤ 2 * w685684 + w661683 + 1, b ^ k * w517237 ≤ b := by
    intro k hk
    have : b ^ k * w517237 = b ^ (k + w661683 + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + w661683 + 1) (by omega)]
  obtain ⟨hA, -⟩ := w768911 n L K v b w112801 V h w517237 hz hh hV w223575 w150084 (by simpa using w521401 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨w455733, w155656⟩ hmb
  have hB := (w768911 n L K v b w112801 V h (b ^ w685684 * w517237) hz hh hV w223575 (mul_nonneg (hp0 _) w150084) (w521401 w685684 (by omega))).2
  obtain ⟨huG, w108786, w457044, -, -, -⟩ := hB u hu1
  obtain ⟨-, w122337, -, w486781, -, -⟩ := hB u⁻¹ w457044
  set δ := b ^ w685684 * (b ^ w685684 * w517237) with hδ
  have w849748 : δ = b ^ (2 * w685684 + w661683 + 1) * r := by rw [hδ, hrm]; ring
  have w522544 : 0 ≤ δ := by rw [w849748]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [w849748]; linarith [hle (2 * w685684 + w661683 + 1) (by omega)]
  have w197401 : r ≤ δ := by rw [w849748]; nlinarith [hp (2 * w685684 + w661683 + 1)]
  have w037486 : b ^ w661683 * δ < 1 := by
    rw [w849748, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have w342113 : w779333 v 1 u.1 := w018114 v w108786 hδ1
  have w524104 : w779333 v 1 (u⁻¹).1 := w018114 v w122337 hδ1
  have w952903 : w581521.L.w954675 L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (w690464 ((w896646 L K).inv_mem huG)).1).1
  refine ⟨u, w938870 L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ w685684 * w517237 = b ^ (w685684 + w661683 + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨w656565, w858996, w398051, w308868⟩ := hQ i hi
  obtain ⟨πi, w499449, w271198, w849354⟩ := w471626 (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have w012153 : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [w012153] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← w486781]
    exact Submodule.mem_map_of_mem (w656565 hx)
  have w633118 : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have w505564 : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, w858996 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← w633118, mulVec_mulVec, w952903 q0.1, ← mulVec_mulVec]
  have w212454 : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := w725803 w505564 w499449 hx
    have w925840 : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have w333658 : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, w890432 L w849354 hz, sub_self]
    have w808970 : x - πi *ᵥ x = 0 := by
      refine w159916 L v w849354 w271198 (hp w661683) w333658 w522544 w037486 (fun s s0 hs => ?_)
      have hq := (w012153 _).1 w925840
      have hsq : v080436 v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using w342113.v821038 hs zero_le_one s0
      obtain ⟨y, hy, w336925, hy2⟩ := w398051 _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine v080436.add (w587134 v (w524104.v821038 hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (w122337.v821038 w336925 w522544 s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact w808970
    rw [this]; exact w516951 L w849354 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have w608196 : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV w212454) (w308868.trans hfin.ge)
  rw [← w608196, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]

theorem w900977 : w350316 := w452075 w214379 w014201 w897762

end w581521.w608183
