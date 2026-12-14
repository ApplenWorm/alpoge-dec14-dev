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
  rw [← w775528.w070763, w775528.w075439, w560912.w226703, w560912.w120078, one_mul]
theorem w263436 (s : OnePoint K) (z : M.F) (x : w775528 Λ M) : w628217.v748064 s z (w560912.v777704 x) = w775528.v748064 s z x :=
  w560912.w401945 (w253695 s z) x
theorem w148742 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : w628217 Λ M) :
    w628217.v748064 s z (a • ξ) = a * w628217.v748064 s z ξ :=
  w560912.w065616 (w253695 s z) a ξ

omit [Infinite K] in
def w632675 (c : w569116 M) (a : ℝ) (ha : 0 < a) : w569116 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem w163332 (c : w569116 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (w632675 c a ha).w034975 Λ f = a • c.w034975 Λ f :=
  w560912.ext (funext fun b => by
    simp only [w569116.w034975, w023178.w120855, w560912.w927538 ha.ne']
    rfl)

omit [Infinite K] in
def w644337 (𝔟 : w657597 M) (h : 𝔟.w015542) : w569116 M where
  step a := if a ≤ 0 then w657597.const ⊤ else if a ≤ 1 then 𝔟 else w657597.const ⊥
  fin := (toFinite ({w657597.const (⊤ : M.Sub Unit), 𝔟, w657597.const ⊥} : Set (w657597 M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(w657597.w079396 _).1, h, (w657597.w079396 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : w657597 M, 𝔠 ≤ w657597.const (⊤ : M.Sub Unit) := fun 𝔠 => w657597.v186788.2 fun e => by
      rw [w657597.w951173]
      exact le_top
    have bot : ∀ 𝔠 : w657597 M, w657597.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => w657597.v186788.2 fun e => by
      rw [w657597.w068711]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem w553629 {f : ℕ} {𝔟 w359321 : w657597 M} (e : 𝔟 = w359321) (h : 𝔟.w015542) (h' : w359321.w015542) :
    w775528.gen Λ f 𝔟 h = w775528.gen Λ f w359321 h' := by subst e; rfl

theorem w182860 (𝔟 : w657597 M) (h : 𝔟.w015542) (f : ℕ) :
    (w644337 𝔟 h).w034975 Λ f = w560912.v777704 (w775528.gen Λ f 𝔟 h) := by
  have w220534 : ∀ (S : M.Sub Unit) (hS : (w657597.const S).w015542),
      w775528.gen Λ f (w657597.const S) hS = w775528.w220534 Λ S :=
    fun S _ => w775528.ext fun _ => w657597.w166962 S _
  refine w560912.ext (funext fun a => ?_)
  simp only [w569116.w034975, w023178.w120855, w560912.w340612]
  split_ifs with h₀ h₁
  · rw [← w775528.w070763, ← w220534 _ (w657597.w079396 _).1]
    exact w553629 (ite_eq_left h₀) _ _
  · exact w553629 ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← w775528.w985357, ← w220534 _ (w657597.w079396 _).1]
    exact w553629 ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : w569116 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem w783438 (t : OnePoint K) : (w004295 t).det ≠ 0 := by
  rw [w554659]
  exact one_ne_zero

omit [Infinite K] in
private theorem w952341 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.w955518 f)

private theorem w821795 (c : w569116 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) = Λ.Q f * w628217.v748064 s z (c.w034975 Λ f) := by
  rw [w569116.w221622, mul_div_cancel₀ _ (w952341 f).ne']

private theorem w679404 (c : w569116 M) (f : ℕ) : √(c.w545985 c) = w225675 (c.w034975 Λ f) := by
  rw [← w569116.w034041 c c f, w903466.w206583, Real.sqrt_sq (w603083 _)]

private theorem w401703 : c.w619297 c' = dist (c.w034975 Λ f) (c'.w034975 Λ f) := by
  rw [w569116.w619297, ← w569116.w034041 (Λ := Λ) c c f, ← w569116.w034041 (Λ := Λ) c' c' f,
    ← w569116.w034041 (Λ := Λ) c c' f, w903466.w206583, w903466.w206583, ← w903466.v758105,
    Real.sqrt_sq dist_nonneg]

private theorem w125893 : c.v892529 (w110438 (w004295 (Λ.v485831 f s))) = (c.w034975 Λ f).v892529 s := by
  rw [w569116.w209835]
  rcases w585828 (Λ.v485831 f s) with e | e
  · rw [e]
  · rw [e]
    refine w560912.ext (funext fun a => ?_)
    simp only [w569116.v892529, w023178.w120855]
    rw [← neg_one_smul K (v749107 _)]
    exact (c.step a).w407761 _ (neg_ne_zero.2 one_ne_zero)

private theorem w427160 :
    Tendsto (fun v : OnePoint K => w530770 z (c.v892529 (v749107 v))) cofinite
      (𝓝 (w530770 (w628217.w220534 Λ z) (c.w034975 Λ f))) := by
  have lim : Tendsto (fun v => w530770 z (c.v892529 (v749107 (Λ.v485831 f v)))) cofinite
      (𝓝 (w530770 (w628217.w220534 Λ z) (c.w034975 Λ f))) :=
    (w628217.w784594 (w628217.w220534 Λ z) (c.w034975 Λ f)).congr fun v => by
      rw [w628217.w714518, w569116.w209835]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.v485831 f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.w463702 f)
  obtain ⟨r, hr⟩ := c.w439061 z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem w939227 :
    w628217.v748064 s z (c.w034975 Λ f) + w530770 (w628217.w220534 Λ z') (c.w034975 Λ f) ≤
      w628217.v748064 s (z ⊞₂ z') (c.w034975 Λ f) := by
  have hr : Tendsto (fun v => w530770 (Λ.Q f • z') (c.v892529 (v749107 v))) cofinite
      (𝓝 (Λ.Q f * w530770 (w628217.w220534 Λ z') (c.w034975 Λ f))) := by
    simpa only [w903466.w126598] using (w427160 c f z').const_mul (Λ.Q f : ℝ)
  have h := w569116.w935685 (w783438 (Λ.v485831 f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← w903466.w658576, w821795, w821795, ← mul_add] at h
  exact le_of_mul_le_mul_left h (w952341 f)

theorem w863565 : w628217.v748064 s z (c.w034975 Λ f) ≤ w530770 z ((c.w034975 Λ f).v892529 s) := by
  have h := w569116.w863831 (w783438 (Λ.v485831 f s)) c (Λ.Q f • z)
  rw [w821795, w125893, w903466.w126598] at h
  exact le_of_mul_le_mul_left h (w952341 f)

theorem w589115 : (w628217.v748064 s z (c.w034975 Λ f) - w628217.v748064 s z' (c.w034975 Λ f)) -
    (w628217.v748064 s z (c'.w034975 Λ f) - w628217.v748064 s z' (c'.w034975 Λ f)) ≤
      dist z z' * dist (c.w034975 Λ f) (c'.w034975 Λ f) := by
  have h := w569116.w169465 (w783438 (Λ.v485831 f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [w821795, w821795, w821795, w821795, w903466.v039638, w401703] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (w952341 f)

theorem w897957 :
    w628217.v748064 s z (c.w034975 Λ f) - w628217.v748064 s z' (c.w034975 Λ f) ≤ dist z z' * w225675 (c.w034975 Λ f) := by
  have h := w569116.w887848 (w783438 (Λ.v485831 f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [w821795, w821795, w903466.v039638, w679404] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (w952341 f)

theorem w224967 : w496661 fun z => w628217.v748064 s z (c.w034975 Λ f) := by
  intro x y t ht
  beta_reduce
  have h := w569116.w508263 (w783438 (Λ.v485831 f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← w903466.w773943 _ _ _ ht, w821795, w821795, w821795] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (w952341 f)

theorem w604690 : w530770 (c.w034975 Λ f) (c'.w034975 Λ f) - √(dist z z' ^ 2 + w225675 (c.w034975 Λ f) ^ 2 -
    2 * (w628217.v748064 s z' (c.w034975 Λ f) - w628217.v748064 s z (c.w034975 Λ f))) * w225675 (c'.w034975 Λ f) ≤
      w628217.v748064 s z' (c'.w034975 Λ f) - w628217.v748064 s z (c'.w034975 Λ f) := by
  have hQ := w952341 (Λ := Λ) f
  have h := w569116.w743235 (w783438 (Λ.v485831 f s)) (w632675 c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← w569116.w034041 (Λ := Λ) _ _ f, ← w569116.w034041 (Λ := Λ) _ _ f,
    w821795, w821795, w821795, w821795, w163332 c (Λ.w955518 f), w903466.w126598,
    w903466.w206583, w903466.w889675, w903466.v039638, w148742, w148742, w679404 c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end w040767
end w904492
end w357961
