import P.M94179

namespace w595962

open Matrix

theorem w101943 {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end w595962

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def w101243 (Λ : AddSubgroup (w340506 ν)) (b : w340506 ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, w040172 b l = n

theorem w073633 {x : w340506 ν} (h : ∀ l, ∃ n : ℤ,
    w040172 (w099752 l) x = n) : ∃ l, x = w099752 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [w040172, w099752, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [w040172, w099752, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem w039523 {Λ : AddSubgroup (w340506 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = w099752 l) {x : w340506 ν}
    (h : ∀ b, w101243 Λ b → ∃ n : ℤ, w040172 b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    w073633 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ w699023 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' w099752 w340534)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, w040172 (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (w099752 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [w040172, w099752, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem w210111 {Λ : AddSubgroup (w340506 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = w099752 l) (b : v892385 ν 2) :
    w101243 Λ ((16 : ℝ) • w680086 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [w881204, smul_smul, w478646,
    w699023]
  generalize (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem w101243.add {Λ : AddSubgroup (w340506 ν)} {b b' : w340506 ν} (h : w101243 Λ b)
    (h' : w101243 Λ b') : w101243 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [w626434, e, e', Int.cast_add]⟩

theorem w951910 {Ω : Matrix ν ν ℂ} (h : w021954 Ω) {Λ : AddSubgroup (w340506 ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = w099752 l)
    {a a' : w340506 ν} {c : ℂ} (k : ∀ t, w101243 Λ ((16 : ℝ) • t) →
      w360844 1 t (w498431 Ω) ((16 : ℝ) • a) = c * w360844 1 t (w498431 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : w340506 ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.w013624 (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [w456002, e, Pi.smul_apply,
        smul_eq_mul] using k _ (w210111 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + w099752 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, w896139]
    norm_num
  have key (t) (ht : w101243 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      w244397 (-(w040172 (w099752 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * w244397
        ((2 * w040172 t (w099752 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.w023966 even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + w680086 b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (w210111 hΛ b))
    have h₂ : w360844 1 (t + w680086 b) (w498431 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (w232323 _) fun z => hb (by
      simp [w456002, w360844, smul_smul, add_assoc, z])
    rw [e', w060287 h, mul_left_inj' h₂] at h₁
    rw [← h₁, w626434, w881204,
      w478646 _ _ (_⁻¹), w896139,
      w844390 (w099752 _), w699023]
    generalize (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (w205253 n ?_).symm
    push_cast
    ring
  refine w039523 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [w040172]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (w232323 _))] at h₁
  obtain ⟨n, hn⟩ := w739347 (h₁.trans (by simp [w040172, w244397]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, w478646, w844390,
    inv_mul_cancel_left₀ (by norm_num)]

end w595962

end
