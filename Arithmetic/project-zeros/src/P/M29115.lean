module

public import P.M22798
public import P.M09036
public import P.M20274
public import P.M82280
public import P.M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w452559
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w987030 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519), w.w819806 cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.w223076 sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure v232698 (w : w178017 L) (sc : w816080) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  w487912 : 100 ≤ sc.T
  w490487 : w.w809109 ^ 10 ≤ sc.T
  thin : w.w183439 sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  w537392 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  w272391 : sc.Y ≤ 2 * sc.lo
  w259121 : 1 ≤ B
  w489573 : B ^ c' ≤ sc.lo
  w876634 : (B * sc.T) ^ c' ≤ sc.ω.Λ
  w314360 : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  w528688 : sc.G = B * sc.T ^ c''
  w120835 : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : w178017 L} {sc : w816080} {c cH c'' c' : ℕ} {B : ℝ}

theorem v232698.v728609 (S : v232698 w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.w809109 ∧ w.w809109 ≤ sc.T := by
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  refine ⟨w110546, hdc, le_trans ?_ S.w490487⟩
  calc w.w809109 = w.w809109 ^ 1 := (pow_one _).symm
    _ ≤ w.w809109 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem w831012 (w : w178017 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.v462080, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem w123536 (S : v232698 w sc c cH c'' c' B) {m : ℕ} {a : w354910 L} (ht : w733139 w sc c B m a) :
    ∃ g : w566519, w.w819806 cH (w816080.depth sc m) g (w816080.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      w354910.w662836 g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, hW⟩, -⟩, w850534, w408410⟩ := ht
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [S.w487912]
  have w814361 := g.w751549
  have w713579 : cH ≤ c'' := by have := S.w120835; omega
  have w085409 : cH ≤ c' := by have := S.hc'; have := S.w120835; omega
  have w054397 : g.β ≤ B := le_trans (le_mul_of_one_le_right w814361.le w857782) w850534
  have w300150 : 0 ≤ g.β * sc.T := by positivity
  have w462571 : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ w300150 w850534 cH).trans (pow_le_pow_right₀ S.w259121 w085409)
  have w874779 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at w665466
    have := (inv_le_inv₀ w814361 (by positivity)).1 w665466
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ w857782 w713579).trans w874779, w462571.trans S.w489573,
    w462571.trans ((pow_le_pow_left₀ (by linarith [S.w259121]) (le_mul_of_one_le_right (by linarith [S.w259121]) w857782) c').trans
      S.w876634), S.w537392, S.thin.v879284, S.w272391⟩, S.thin, S.w490487⟩, w054397, w850534, w408410⟩

end

section
variable {w : w178017 L} {sc : w816080} {c cH c'' c' : ℕ} {B : ℝ}

theorem w210868 {c₁ : ℕ} (w702812 : w987030 L c₁ cH) (S : v232698 w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : w354910 L} (ht : w733139 w sc c B m a) (hq : w668408 w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.w223076 sc.ω β q (w816080.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, w850534, w327626, w408410⟩ := w123536 S ht
  have hn : (w816080.depth sc m).n = m := w816080.w495889 ht.1 ht.2.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [S.w487912]
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have w085409 : cH ≤ c' := by have := S.hc'; have := S.w120835; omega
    exact (pow_le_pow_left₀ (by positivity [g.w751549]) w327626 cH).trans
      ((pow_le_pow_right₀ S.w259121 w085409).trans S.w489573)
  have w910240 : sc.Y ^ (w816080.depth sc m).n * (g.β * (w816080.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.w751549])) w190203.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have w354342 : (q : ℝ) ≤ Real.exp (w816080.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have w823810 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have w110546 := (v232698.v728609 S).1
    have w463900 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left w823810 w110546) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 w463900
  have hst : w849085 (w816080.depth sc m).n (a β) := by rw [hn]; exact (w408410 β).1
  obtain ⟨J⟩ := w702812 w β (w816080.depth sc m) g hW (a β) q hst (w408410 β).2.1 (w408410 β).2.2 w910240 w354342
  obtain ⟨J', -⟩ := w883580.Field.v690086.w178017.w223076.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right w850534 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def w767388 (w : w178017 L) (sc : w816080) (c : ℕ) (B : ℝ) (a : w354910 L) (q : ℕ) : Prop :=
  ∃ m, w733139 w sc c B m a ∧ w668408 w sc m q

open Classical in
def w324956 {c₁ : ℕ} (w702812 : w987030 L c₁ cH) (S : v232698 w sc c cH c'' c' B) {a : w354910 L} {q : ℕ} [NeZero q]
    (h : w767388 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.w223076 sc.ω β q (w816080.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (w210868 w702812 S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def w293067 {c₁ : ℕ} (w702812 : w987030 L c₁ cH) (S : v232698 w sc c cH c'' c' B) (a : w354910 L) (q : ℕ) [NeZero q]
    (X : w131897 → w778835 w.D q) : w.W.M.F :=
  if h : w767388 w sc c B a q then w381257 Finset.univ fun β => if a β = 0 then 0 else (w324956 w702812 S h β).Y X else 0

open Classical in
theorem v461636 {a : w354910 L} {q m : ℕ} (h : w767388 w sc c B a q) (ht : w733139 w sc c B m a) (hq : w668408 w sc m q) :
    (w816080.depth sc (Nat.find h)).n ≤ (w816080.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [w816080.w495889 h0.1.1 h0.1.2.1, w816080.w495889 ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem w495018 {a : w354910 L} {q : ℕ} (h : w767388 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w849085 (w816080.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [w816080.w495889 h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, w408410⟩ := h0.1
  exact (w408410 β).1

end

section
variable {w : w178017 L} {sc : w816080} {c cH c'' c' : ℕ} {B : ℝ} (w702812 : w987030 L (c + 10) cH)
  (S : v232698 w sc c cH c'' c' B)

theorem w531677 {m q : ℕ} {a : w354910 L} (ht : w733139 w sc c B m a) (hq : w668408 w sc m q) : w767388 w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem w191849 {a : w354910 L} {q : ℕ} [NeZero q] (h : w767388 w sc c B a q) (X : w131897 → w778835 w.D q) :
    w293067 w702812 S a q X = w381257 Finset.univ fun β => if a β = 0 then 0 else (w324956 w702812 S h β).Y X := by
  simp only [w293067, dif_pos h]

theorem w565606 {m q : ℕ} [NeZero q] {a : w354910 L} (ht : w733139 w sc c B m a) (hq : w668408 w sc m q) :
    Eqv (w293067 w702812 S a q) := by
  classical
  have h := w531677 ht hq
  intro g E hE
  rw [w191849 w702812 S h, w191849 w702812 S h, w357961.w080701.w093033]
  congr 1
  funext β
  split_ifs
  · exact w357961.w080701.w834850 g
  · exact (w324956 w702812 S h β).eqv g E hE

theorem w613868 {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q) (ht : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hX : w369767 X) : w521195 (w293067 w702812 S a q X) := by
  classical
  have h := w531677 ht hq
  rw [w191849 w702812 S h]
  refine w883580.Field.v690086.w993584.w088508.w398724 w _ fun β _ => ?_
  split_ifs
  · haveI := w.w175832
    exact w357961.w080701.w368836.w019281
  · exact (w324956 w702812 S h β).w252960 X hX

theorem w449194 {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q) (ht : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hX : w369767 X) : v050344 X (w293067 w702812 S a q X) := by
  classical
  have h := w531677 ht hq
  rw [w191849 w702812 S h]
  refine w883580.Field.v690086.w993584.w088508.w185167 w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => w357961.w080701.w834850 g
  · exact (w324956 w702812 S h β).fix X hX

theorem w980081 {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q) (ht : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hX : w369767 X) : w.v090508 (w293067 w702812 S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := w531677 ht hq
  rw [w191849 w702812 S h]
  obtain ⟨w110546, hdc, w251034⟩ := S.v728609
  have hT := S.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (w324956 w702812 S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).v463997 = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact w560912.w745794
    · exact w883580.Field.v690086.w178017.w223076.v463997 w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.v090508 (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact w797323.w851108 w (by positivity) (by have := S.w259121; positivity) (by positivity)
    · exact (w324956 w702812 S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := w268614.w654004 (w807418 := Fintype.card w.D) hT S.w259121 rfl w110546 hdc w251034
    S.w120835 S.hc' S.w876634
  obtain ⟨h1, -⟩ := w.w250156 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, w831012]) w.v304463 x (fun _ => 1) sc.ω S.thin.w131364 (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ w857782) (by have := S.w259121; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.w528688, S.w314360]
  exact w883580.Field.v690086.w178017.v090508.mono w h1 hR hH he

theorem w219772 (q : ℕ) [NeZero q] (X : w131897 → w778835 w.D q) : w293067 w702812 S (0 : w354910 L) q X = 0 := by
  classical
  unfold w293067
  split_ifs with h
  · exact w357961.w080701.w352282.w131576 fun β _ => if_pos rfl
  · rfl

end

end w920300.v476373.w452559
