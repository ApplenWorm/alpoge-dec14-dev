module
public import P.M97616
public import P.M83547
public import P.M75994
public import P.M55214
public import P.M73993

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem w441369 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (hE : w369767 E) (e : Γ ≃ Δ) :
    w369767 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem w596345 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) :
    w849085 n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem w008136 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) :
    w849085 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem w992502 {ω : v052466} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : w263960 ω S n x)
    (hy : w263960 ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    w263960 ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem w169379 {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : w263960 ω S n a) (θ : ℝ≥0) : w263960 ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => w596345 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem w472473 {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : w263960 ω S n a) (θ : ℝ≥0) : w263960 ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => w008136 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem w105884 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') : w.w323743 ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem w862188 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.v753664 ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.v753664 ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let w169351 : ((γ : σ' ⊕ σ) → w778835 w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → w778835 w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → w131897 → w778835 w.D (Sum.elim q q' γ) := fun γ o => w169351 (fun δ => X δ o) γ
  have hY : w369767 fun o γ => Y γ o := w441369 hX w169351
  have h1 := (h Y hY).v182645 hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => w136914 (w.v072991 β) (X γ o)) =
      (fun γ o => w136914 (w.v072991 β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

private theorem w069719 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) (hb : w263960 ω S n b) (hab : w263960 ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.w323743 ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (w681963 : e' ≤ 1) (h : w.v753664 ω S n a β q B e) (h' : w.v753664 ω S n b β q B' e') :
    w.v753664 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact w178017.w463243.add hreg (w990789 w hS hreg.2.1 ha hq hX) (w990789 w hS hreg.2.1 hb hq hX)
    (w990789 w hS hreg.2.1 hab hq hX) hB hB' he w681963 (h X hX) (h' X hX)

private theorem w950837 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have w687945 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, w687945.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem w178017.v753664.v551651 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.w323743 ω S n q)
    (w720522 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.v753664 ω S n a β q B e) :
    w.v753664 ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, w687945, hS', w736210⟩ := w950837 hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have := ω.w654244
    simp [w713276] at this
  have w264161 : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have w047459 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have w376869 := w720522 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have w773064 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have w438287 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have w560937 : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have w157548 : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ w264161]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have w492324 : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := w047459 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := w492324 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ w264161).mp this
  have hq' : w.w323743 ω S n q' := fun α => by
    refine ⟨?_, w047459 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := w985840 α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (w492324 α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (w492324 α) hle) hd).trans (hq α).1
  have w217862 := w178017.v753664.split hreg ha hσ hq hq' w985840 hθ (by linarith) (by linarith) h
  have hst := w992502 (w169379 ha θ) (w472473 ha θ) (by linarith)
  have hd := w178017.v753664.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (w105884 hq hq') (by linarith) (by linarith) w217862
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem w178017.v753664.v036057 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.v753664 ω S n a β q B e) :
    w.v753664 ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, w687945, hS', w736210⟩ := w950837 hreg
  have w217862 := w178017.v753664.split hreg ha hσ hq hq' w985840 hθ (by linarith) (by linarith) h
  have w221939 := w862188 (w992502 (w169379 ha θ) (w472473 ha θ) (by linarith)) w217862
  have hst := w992502 (w472473 ha θ) (w169379 ha θ) (by linarith)
  have hd := w178017.v753664.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (w105884 hq' hq) (by linarith) (by linarith) w221939
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem w178017.v753664.v092244 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.v753664 ω S n a β q B e) : w.v753664 ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := w178017.v753664.v036057 hreg ha hσ hq hq' w985840 (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc

theorem w178017.v753664.v769418 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hb : w263960 ω S n b) (hab : w263960 ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.w323743 ω S n q) (w720522 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (w808111 : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (w681963 : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.v753664 ω S n a β q B e) (h' : w.v753664 ω S n b β q B' e') :
    w.v753664 ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) β q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, w687945, hS', w736210⟩ := w950837 hreg
  have hs := w069719 hreg ha hb hab hq hB hB' he w681963 h h'
  have hm := w178017.v753664.v551651 hreg hab hσ hq w720522 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) w808111 hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem w178017.v753664.add {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hb : w263960 ω S n b) (hab : w263960 ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.w323743 ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (w681963 : e' ≤ 1)
    (h : w.v753664 ω S n a β q B e) (h' : w.v753664 ω S n b β q B' e') :
    w.v753664 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact w069719 hreg ha hb hab hq hB hB' he w681963 h h'

theorem w178017.v753664.smul {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : w263960 ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.w323743 ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.v753664 ω S n a β q B e) :
    w.v753664 ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact w178017.w463243.smul hreg (w990789 w hS hreg.2.1 ha hq hX) hc (w990789 w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem w178017.v753664.v078602 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, w263960 ω S n (a i)) (hsum : w263960 ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.w323743 ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.v753664 ω S n (a i) β q (B i) (e i)) :
    w.v753664 ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact w178017.w463243.v078602 hreg s hs (fun i hi => w990789 w hS hreg.2.1 (ha i hi) hq hX)
    (w990789 w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end w883580.Field.v690086
