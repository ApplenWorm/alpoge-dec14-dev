import P.M58505
import P.M89814

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def w101243 (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem w376303 {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (w502884 l) x = n) : ∃ l, x = w502884 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, w502884, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, w502884, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem w039523 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = w502884 l) {x : V ν}
    (h : ∀ b, w101243 Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := w376303 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ w561525.w319795 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' w502884 w561525.w240570)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (w502884 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, w502884, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem w523697 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = w502884 l) (b : w529675 ν 2) :
    w101243 Λ ((16 : ℝ) • v749107 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [w561525.w971033, smul_smul, w561525.w370283, w561525.w319795]
  generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem w101243.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : w101243 Λ b) (h' : w101243 Λ b') : w101243 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [w561525.w728276, e, e', Int.cast_add]⟩

theorem w951910 {Ω : Matrix ν ν ℂ} (h : w421579 Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = w502884 l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, w101243 Λ ((16 : ℝ) • t) →
      v159054 1 t (w385834 Ω) ((16 : ℝ) • a) = c * v159054 1 t (w385834 Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.v803332 (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [w242173.K.v821038, e, Pi.smul_apply, smul_eq_mul] using k _ (w523697 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + w502884 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, w561525.w586524]
    norm_num
  have key (t) (ht : w101243 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (w502884 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (w502884 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.w937067 even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + v749107 b) (smul_add (16 : ℝ) t _ ▸ ht.add (w523697 hΛ b))
    have h₂ : v159054 1 (t + v749107 b) (w385834 Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (w561525.w714227 _) fun z => hb (by
      simp [w242173.K.v821038, v159054, smul_smul, add_assoc, z])
    rw [e', w296844 h, mul_left_inj' h₂] at h₁
    rw [← h₁, w561525.w728276, w561525.w971033, w561525.w370283 _ _ (_⁻¹), w561525.w586524, w561525.w542873 (w502884 _), w561525.w319795]
    generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (w561525.w001669 n ?_).symm
    push_cast
    ring
  refine w039523 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (w561525.w714227 _))] at h₁
  obtain ⟨n, hn⟩ := w431108 (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, w561525.w370283, w561525.w542873, inv_mul_cancel_left₀ (by norm_num)]

end w595962
