module

public import P.M26907
public import P.M09036
public import P.M66853
public import P.M71103
public import P.M18843
public import P.M27767

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w263595

open w883580 w883580.Field w357961 w357961.w080701 w357961.w080701.w063112 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w068565 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∀ p ∈ R.w002556, w231743.w182585 * R.w141361 - w231743.w182585 * w231743.x ^ (-8 : ℝ) ≤
        (R.w120706 p.1).b (R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨1, fun w231743 R hx v _ X w698149 hU p _ => ?_⟩⟩
  haveI := w231743.w107780
  have w019127 : (0 : ℝ) < R.Z := by linarith [R.w472339]
  have hh : 0 < w231743.h := lt_of_lt_of_le (by positivity) R.w723118
  have hx0 : 0 < w231743.x := by linarith
  have ht : 0 ≤ w231743.w182585 := by unfold w177254.w182585 w177254.a₀; positivity
  let e : (R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q') ≃
      (R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + w909024 (w231743.w.v072991 1) w231743.q (-w136914 (w231743.w.v072991 1) (z.2 (R.w600635 k))), z.2)
      invFun := fun z => (fun k => z.1 k - w909024 (w231743.w.v072991 1) w231743.q (-w136914 (w231743.w.v072991 1) (z.2 (R.w600635 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : w369767 fun o => ((fun k => X k o), fun b => w698149 b o) := hU
  have w494636 : w369767 (v908891 (fun o k => R.w521003 X w698149 k o) (fun o b => w698149 b o)) := w523873 hU' e
  have w767853 : w369767 (fun o k => R.w521003 X w698149 k o) := w812984 w494636
  have hL2 : Loc (fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)),
      fun k => R.w521003 X w698149 k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have w755456 : ∀ b, w698149 b ω = w698149 b ω' := fun b => congrFun h2 b
    simp only [w497097.w521003, w883580.Field.v690086.w178017.w425505, w883580.Field.v690086.w178017.w623945, hX, w755456]
  have w876978 : (R.w350316 X w698149).v463997 = 0 := (w386961 w767853.1).v463997
  have w272629 : (w231743.w182585.toNNReal • R.w367924 X w698149).v463997 = 0 := by
    rw [w560912.w064075]
    unfold w497097.w367924
    rw [(w386961 hL2).v463997, mul_zero]
  have hb := ((R.w120706 p.1).v485645.w429547 (R.w350316 X w698149) (w231743.w182585.toNNReal • R.w367924 X w698149)).1
  have hip : w530770 (R.w350316 X w698149) (R.w367924 X w698149) = R.w141361 := by
    rw [w044525]
    unfold w497097.w367924 w497097.w350316
    rw [w040912 hL2 (w240671 (fun o b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o))
      (fun o k => R.w521003 X w698149 k o)), w293663 w767853]
    unfold w497097.w141361
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [w883580.w738729 w876978, w883580.w738729 w272629, w659468, hip, Real.coe_toNNReal _ ht] at hb
  have w418287 : 0 ≤ w231743.w182585 * w231743.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show w231743.w182585 * R.w141361 - w231743.w182585 * w231743.x ^ (-8 : ℝ) ≤
    (R.w120706 p.1).v485645.b (R.w350316 X w698149) ((R.w120706 p.1).v485645.v885041 (w231743.w182585.toNNReal • R.w367924 X w698149))
  linarith

end w920300.w263595
