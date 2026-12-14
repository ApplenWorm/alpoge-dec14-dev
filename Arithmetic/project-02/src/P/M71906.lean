import P.M31453

noncomputable section
namespace w439130.v240138.w235297
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class v479324 {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : w728756
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] v479324.alg v479324.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K}

theorem v627290 (L : Type) [Field L] [Algebra K L] [w523590 K L] (h : w728756) (r : ∀ q : ℚ, (q : K) ∈ W) : v479324 W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem v171196 {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem w264471 {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ w163803 R f :=
  isIntegral_algebraMap (x := (⟨_, w394308 h⟩ : gen R {f}))

theorem w433468 {R : Subring K} {f : L} : f ∈ w163803 R f :=
  isIntegral_algebraMap (x := (⟨_, w551681 rfl⟩ : gen R {f}))

theorem w957299 {U : ValuationSubring L} (h : w652623 W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← v171196, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : v479324 W] {f x y : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}

instance (V : v005280 L W) : w523590 (ResidueField W) V.v760515 := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem w601184 (h : w492574 K V.V x) : Transcendental (ResidueField W) (V.v040221 x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem w324472 (b : v782116 L W) : w652623 W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem w675929 (b : v782116 L W) (x : L) : ¬ w492574 K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem w696531 : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem w284075 : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem w095504 : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, v171196, w696531, ← not_lt (a := b.ring.valuation x), w284075,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem w667199 (Q : v921748 K L) : w652623 W (w404988 W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem w997696 (Q : v921748 K L) (x : L) : ¬ w492574 K (w404988 W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem w935751 {Q : v921748 K L} : x ∈ w404988 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem w217868 {Q : v921748 K L} (h : Q.1 x < 1) : (w404988 W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.w406644 h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem w062381 : (w037300 W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem v900321 : x ∈ w163803 (⊤ : Subring K) f ↔ ∀ Q : v921748 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem w708764 : x ∈ w163803 W.toSubring f ↔ (∀ Q : v921748 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ w037300 W f, x ∈ V.V := by
  rw [← v900321 (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem w046100 (hV : V ∈ w037300 W f) (h : x ∈ w163803 W.toSubring f) : x ∈ V.V := ((w708764 hf).1 h).2 V hV

theorem w918562 (hU : w652623 W U) (h : f ∈ U) :
    x ∈ v807956 W f U ↔ ∃ s ∈ w163803 W.toSubring f, U.valuation s = 1 ∧ s * x ∈ w163803 W.toSubring f :=
  (H.h.w868155 K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem w041859 (hU : w652623 W U) (h : f ∈ U) : w163803 W.toSubring f ≤ v807956 W f U := fun x hx =>
  (w918562 hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem w033326 (hU : w652623 W U) (h : x ∈ v807956 W f U) : x ∈ U := (H.h.w868155 K L W H.rat f hf U hU).2.2.1 h

theorem w866426 (hU : w652623 W U) (h : x ∈ v807956 W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ v807956 W f U :=
  (H.h.w868155 K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem w825748 (hU : w652623 W U) : v807956 W f⁻¹ U = v807956 W f U := (H.h.w868155 K L W H.rat f hf U hU).2.1

theorem w564741 (hU : w652623 W U) (hU' : w652623 W U') (e : v807956 W f U = v807956 W f U') (h : x ∈ v807956 W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.w868155 K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem w175212 (hU : w652623 W U) (hU' : w652623 W U') (e : v807956 W f U = v807956 W f U') (h : x ∈ v807956 W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (v171196.2 (w033326 hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (w564741 hf hU' hU e.symm (e ▸ h) c).ne h')

theorem w709432 (hU : w652623 W U) (hU' : w652623 W U') (e : v807956 W f U = v807956 W f U') (h : f ∈ U) : f ∈ U' :=
  w033326 hf hU' (e ▸ w041859 hf hU h w433468)

theorem w957086 (h : f ∈ b.ring) (hx : x ∈ w163803 W.toSubring f) : b.2.1 (b.1.v040221 x) ≤ 1 :=
  (w696531.1 (w033326 hf (w324472 b) (w041859 hf (w324472 b) h hx))).2

omit hf in
theorem w801061 (h : x ∈ V.V) (a : W) :
    V.v040221 (x - algebraMap K L a) = V.v040221 x - algebraMap _ _ (residue W a) := by
  rw [V.w286203 h ((V.above _).2 a.2), V.w369072]

omit hf in
theorem w065115 (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := w696531.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.v040221 x))
  exact ⟨a, w284075.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [w801061 h1, e]; exact b.2.w350113 h2⟩⟩

theorem w355225 (h : f ∈ b.ring) (e : b.v807956 f = b'.v807956 f) (hx : x ∈ b.v807956 f) :
    b.2.ev (b.1.v040221 x) = b'.2.ev (b'.1.v040221 x) := by
  have m := w033326 hf (w324472 b) hx
  have m' := w033326 hf (w324472 b') (show x ∈ b'.v807956 f from e ▸ hx)
  obtain ⟨a, ha⟩ := w065115 m
  have ha' := w564741 hf (w324472 b) (w324472 b') e
    (sub_mem hx (w041859 hf (w324472 b) h (w264471 a.2))) ha
  have h1 := (w284075.1 ha).2
  have h2 := (w284075.1 ha').2
  rw [w801061 (w696531.1 m).1] at h1
  rw [w801061 (w696531.1 m').1] at h2
  rw [b.2.w362701 h1, b'.2.w362701 h2]

theorem w108987 (h : f ∈ b.ring) (e : b.v807956 f = b'.v807956 f) (hx : x ∈ w163803 W.toSubring f) (hy : y ∈ w163803 W.toSubring f)
    (hu : b.2.1 (b.1.v040221 y) = 1) : b.2.ev (b.1.v040221 x / b.1.v040221 y) = b'.2.ev (b'.1.v040221 x / b'.1.v040221 y) := by
  have x1 := w041859 hf (w324472 b) h hx
  have w223984 := w041859 hf (w324472 b) h hy
  have u1 := w095504.2 ⟨(w696531.1 (w033326 hf (w324472 b) w223984)).1, hu⟩
  have w780697 := (w095504.1 (w175212 hf (w324472 b) (w324472 b') e w223984 u1)).2
  rw [← b.1.w902229 (w696531.1 (w033326 hf (w324472 b) x1)).1 (b.1.w341591.1 fun c => by simp [c] at hu),
    ← b'.1.w902229 (w696531.1 (w033326 hf (w324472 b') (show x ∈ b'.v807956 f from e ▸ x1))).1
      (b'.1.w341591.1 fun c => by simp [c] at w780697), div_eq_mul_inv]
  exact w355225 hf h e (mul_mem x1 (w866426 hf (w324472 b) w223984 u1))

theorem v563462 (x0 : x ≠ 0) (hx : ∀ Q : v921748 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ w037300 W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ w163803 W.toSubring f := by
  choose a ha using fun V : v005280 L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (w062381 (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (w708764 hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← v171196, map_div₀, ha, ← map_div₀, ← map_div₀, v171196, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem w184661 (hx : x ∈ w163803 W.toSubring f) (h : ∀ V ∈ w037300 W f, V.v040221 x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ w163803 W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, w310890, ⟨V, hV, e⟩, m⟩ := v563462 (W := W) hf x0 ((w708764 hf).1 hx).1
  have := (w957299 V.above).1 (e ▸ (V.w149667 (w046100 hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end w439130.v240138.w235297
