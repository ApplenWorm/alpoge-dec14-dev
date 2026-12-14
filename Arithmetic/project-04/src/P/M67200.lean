module

public import P.M41177
public import P.M03533

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w040767

theorem w253695 (s : OnePoint K) (z : M.F) : w775528.v748064 s z (⊥ : w775528 Λ M) = 0 := by
  rw [← w775528.w985357, w775528.w075439, w560912.w390320, w468558]
theorem w391850 (s : OnePoint K) (z : M.F) : w775528.v748064 s z (⊤ : w775528 Λ M) = z.v463997 := by
  rw [← w775528.w070763, w775528.w075439, w560912.w259590]
theorem w263436 (s : OnePoint K) (z : M.F) (x : w775528 Λ M) : w628217.v748064 s z (w560912.v777704 x) = w775528.v748064 s z x :=
  w560912.w401945 (w253695 s z) x
theorem w148742 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : w628217 Λ M) : w628217.v748064 s z (a • ξ) = a * w628217.v748064 s z ξ :=
  w560912.w065616 (w253695 s z) a ξ

omit [Infinite K] in
def w632675 (c : w569116 M) (a : ℝ) (ha : 0 < a) : w569116 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem w163332 (c : w569116 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (w632675 c a ha).w034975 Λ f = a • c.w034975 Λ f :=
  w560912.ext (funext fun b => (w560912.w927538 ha.ne' (c.w034975 Λ f) b).symm)

omit [Infinite K] in
def w644337 (𝔟 : w657597 M) (h : 𝔟.w015542) : w569116 M where
  step a := if a ≤ 0 then w657597.const ⊤ else if a ≤ 1 then 𝔟 else w657597.const ⊥
  fin := (toFinite {w657597.const ⊤, 𝔟, w657597.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(w657597.w079396 _).1, h, (w657597.w079396 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : w657597 M, 𝔠 ≤ w657597.const ⊤ := fun 𝔠 e => le_top.trans (w657597.w951173 e).ge
    have bot : ∀ 𝔠 : w657597 M, w657597.const ⊥ ≤ 𝔠 := fun 𝔠 e => (w657597.w068711 e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem w182860 (𝔟 : w657597 M) (h : 𝔟.w015542) (f : ℕ) :
    (w644337 𝔟 h).w034975 Λ f = w560912.v777704 (w775528.gen Λ f 𝔟 h) := by
  refine w628217.w028829 _ _ fun s => w560912.ext (funext fun a => ?_)
  change w657597.v892529 (if a ≤ 0 then w657597.const ⊤ else if a ≤ 1 then 𝔟 else w657597.const ⊥) _ =
    ((w560912.v777704 (w775528.gen Λ f 𝔟 h)).step a).1 s
  rw [w560912.w340612]
  split_ifs
  exacts [(w657597.w166962 ..).trans (w775528.w040380 s).symm, rfl, (w657597.w166962 ..).trans (w775528.w402748 s).symm]

variable (c c' : w569116 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem w783438 : (w004295 s).det ≠ 0 := by rw [w554659]; exact one_ne_zero
omit [Infinite K] in
private theorem w955518 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.w955518 f)

private theorem w821795 : c.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) = Λ.Q f * w628217.v748064 s z (c.w034975 Λ f) := by
  rw [w569116.w221622, mul_div_cancel₀ _ (w955518 f).ne']

private theorem w679404 : √(c.w545985 c) = w225675 (c.w034975 Λ f) := by
  rw [← w569116.w034041 (Λ := Λ) c c f, w206583, Real.sqrt_sq (w603083 _)]

private theorem w401703 : c.w619297 c' = dist (c.w034975 Λ f) (c'.w034975 Λ f) := by
  rw [w569116.w619297, ← w569116.w034041 (Λ := Λ) c c f, ← w569116.w034041 (Λ := Λ) c' c' f,
    ← w569116.w034041 (Λ := Λ) c c' f, w206583, w206583, ← v758105, Real.sqrt_sq dist_nonneg]

private theorem w125893 : c.v892529 (w110438 (w004295 (Λ.v485831 f s))) = (c.w034975 Λ f).v892529 s := by
  rw [w569116.w209835]
  rcases w585828 (Λ.v485831 f s) with e | e
  · rw [e]
  · refine w560912.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).w407761 _ (neg_ne_zero.2 one_ne_zero)

private theorem w427160 :
    Tendsto (fun v : OnePoint K => w530770 z (c.v892529 (v749107 v))) cofinite (𝓝 (w530770 (w628217.w220534 Λ z) (c.w034975 Λ f))) := by
  have := (w628217.w784594 (w628217.w220534 Λ z) (c.w034975 Λ f)).comp
    (Function.LeftInverse.injective (Λ.w447324 f)).tendsto_cofinite
  simpa only [Function.comp_def, w628217.w714518, w569116.w209835, Λ.w447324] using this

theorem w939227 : w628217.v748064 s z (c.w034975 Λ f) + w530770 (w628217.w220534 Λ z') (c.w034975 Λ f) ≤ w628217.v748064 s (z ⊞₂ z') (c.w034975 Λ f) := by
  have := c.w935685 (w783438 (Λ.v485831 f s)) (Λ.Q f • z) (Λ.Q f • z') (w427160 (Λ := Λ) c f _)
  rw [← w658576, w821795, w821795, w628217.w591086, w126598, ← mul_add] at this
  exact le_of_mul_le_mul_left this (w955518 f)

theorem w863565 : w628217.v748064 s z (c.w034975 Λ f) ≤ w530770 z ((c.w034975 Λ f).v892529 s) := by
  have := c.w863831 (w783438 (Λ.v485831 f s)) (Λ.Q f • z)
  rw [w821795, w125893, w126598] at this
  exact le_of_mul_le_mul_left this (w955518 f)

theorem w589115 : (w628217.v748064 s z (c.w034975 Λ f) - w628217.v748064 s z' (c.w034975 Λ f)) -
    (w628217.v748064 s z (c'.w034975 Λ f) - w628217.v748064 s z' (c'.w034975 Λ f)) ≤ dist z z' * dist (c.w034975 Λ f) (c'.w034975 Λ f) := by
  have := c.w169465 (w783438 (Λ.v485831 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [w821795, w821795, w821795, w821795, w903466.v039638, w401703 (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (w955518 f)

theorem w897957 : w628217.v748064 s z (c.w034975 Λ f) - w628217.v748064 s z' (c.w034975 Λ f) ≤ dist z z' * w225675 (c.w034975 Λ f) := by
  have := c.w887848 (w783438 (Λ.v485831 f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [w821795, w821795, w903466.v039638, w679404 (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (w955518 f)

theorem w224967 : w496661 fun z => w628217.v748064 s z (c.w034975 Λ f) := fun z z' t ht => by
  have := c.w508263 (w783438 (Λ.v485831 f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← w903466.w773943 _ _ _ ht, w821795, w821795, w821795, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (w955518 f)

theorem w604690 : w530770 (c.w034975 Λ f) (c'.w034975 Λ f) - √(dist z z' ^ 2 + w225675 (c.w034975 Λ f) ^ 2 -
    2 * (w628217.v748064 s z' (c.w034975 Λ f) - w628217.v748064 s z (c.w034975 Λ f))) * w225675 (c'.w034975 Λ f) ≤
      w628217.v748064 s z' (c'.w034975 Λ f) - w628217.v748064 s z (c'.w034975 Λ f) := by
  have := (w632675 c (Λ.Q f) (Λ.w955518 f)).w743235 (w783438 (Λ.v485831 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [w821795, w821795, w821795, w821795, w679404 (Λ := Λ) c' f, ← w569116.w034041 (Λ := Λ) _ _ f,
    ← w569116.w034041 (Λ := Λ) _ _ f, w163332 c (Λ.w955518 f), w148742, w148742, w206583, w889675,
    w126598, w903466.v039638] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (w955518 (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (w955518 f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (w955518 f)

end w040767
end w904492
end w357961
