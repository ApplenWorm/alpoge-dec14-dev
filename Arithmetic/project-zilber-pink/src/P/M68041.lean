module
public import P.M70976
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w323032.w426546
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032
open w357961.w080701.w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def w097735 {w : w178017 L} {w340002 : ν → ℕ} (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (x y : ν) :
    ∀ i : w130799 x y ⊕ Unit, w131897 → w778835 w.D (w510497 w340002 x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def w050890 (w : w178017 L) (w340002 : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, w778835 w.D (w340002 γ)) ≃ w778835 w.D (w340002 x) × w378841 w w340002 x y × w778835 w.D (w340002 y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, w188269⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def w761162 (w : w178017 L) (w340002 : ν → ℕ) (x y : ν) :
    w378841 w w340002 x y × w778835 w.D (w340002 y) ≃ ∀ i : w130799 x y ⊕ Unit, w778835 w.D (w510497 w340002 x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : w178017 L} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]

theorem w263571 {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    w369767 fun o => (X x o, (fun γ : w130799 x y => X γ.1 o), X y o) :=
  w523873 hX (w050890 w w340002 x y hxy)

theorem w229159 {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    w369767 fun o i => w097735 X x y i o := by
  have h₁ : w369767 fun o => ((fun γ : w130799 x y => X γ.1 o), X y o) :=
    w949131 (E := X x) (E' := fun o => ((fun γ : w130799 x y => X γ.1 o), X y o)) (w263571 hX hxy)
  have h₂ := w523873 h₁ (w761162 w w340002 x y)
  have e : (fun o i => w097735 X x y i o) = fun o => w761162 w w340002 x y ((fun γ : w130799 x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem w991810 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, w131897 → Γ i} (h : w369767 fun o i => E i o) (i : ι) : w369767 (E i) :=
  w812984 (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (w523873 h (Equiv.piSplitAt i Γ))

theorem w515253 {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (w778835 w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem w997624 {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have w911673 : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : w816080} {g : w566519} {c₂ cF : ℕ} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem w102721 (K : w446630 w c₂ cF sc g w465045 σ p κ) :
    1 ≤ g.β ∧ 100 ≤ w465045 ∧ w465045 ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ w465045 ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.w654594.1.2.2.2.1
  have w132871 := K.w509209
  have w414016 : w465045 ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ w465045 := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (w147085 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.w534064]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.w694196 P hP).2
  exact ⟨hβ, w132871, w414016, hd, hY⟩

theorem w175726 (K : w446630 w c₂ cF sc g w465045 σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.w677233 N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, w414016, -, hY⟩ := w102721 K
  obtain ⟨-, hn, hY', hT', -⟩ := K.w953151
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.w487912]
  refine ⟨le_trans ?_ hs, hl.trans w414016⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem w908485 (K : w446630 w c₂ cF sc g w465045 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.w702867 w340002 a) (hν : (Fintype.card ν : ℝ) ≤ w465045 ^ 4 + 2)
    {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x) (τ : L ≃ₐ[ℚ] L) {w056814 : ℝ} (w106705 : g.β ≤ w056814) (w568160 : w056814 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (w328243 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y),
      w750388 x y hxy X a τ w056814 w696289 := by
  obtain ⟨hβ, w132871, w414016, hd, hY⟩ := w102721 K
  have hT := sc.w487912
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w247376 : (Fintype.card ν : ℝ) ≤ w465045 ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (w130799 x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (w585325 x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ w465045 * (w465045 ^ 4 + 2) :=
          mul_le_mul hd w247376 (Nat.cast_nonneg _) (by linarith)
      _ ≤ w465045 ^ 30 := w997624 w132871
  have w220781 : (Fintype.card (w130799 x y) : ℝ) ≤ w465045 ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans w247376
  have w882551 : (Fintype.card (w378841 w w340002 x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : w130799 x y, (Fintype.card (w778835 w.D (w340002 γ.1)) : ℝ)) ≤ ∏ w472892 : w130799 x y, Real.exp w465045 :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => w515253 (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (w130799 x y) * w465045) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (w130799 x y) : ℝ) * w465045 ≤ (w465045 ^ 4 + 2) * w465045 :=
                mul_le_mul_of_nonneg_right w220781 (by linarith)
            _ = w465045 * (w465045 ^ 4 + 2) := by ring
            _ ≤ w465045 ^ 30 := w997624 w132871
  have w595072 : (Fintype.card (w778835 w.D (w340002 y)) : ℝ) ≤ Real.exp sc.T :=
    (w515253 (hK.2 y).2.2).trans (Real.exp_le_exp.mpr w414016)
  have w776178 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w510497 w340002 x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (w510497 w340002 x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact w175726 K hc (hK.2 γ.1)
    · exact w175726 K hc (hK.2 y)
  have hU := w229159 hX hxy
  have w290250 : ∀ P ∈ sc.ω.S, ∃ E : (w130799 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (w097735 X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.w467740 := K.w654594.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with w332491
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with w357003
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have w931902 : (0 : ℝ) < M := by nlinarith
    have w304493 : 0 < M := by exact_mod_cast w931902
    have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w773064 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.w715382 hPs sc.n (q := w510497 w340002 x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ w304493)
      (fun i => by
        have h₁ := (w776178 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) w931902.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (w097735 X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.w654594.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ w773064.ne',
      div_le_div_iff₀ w931902 (by norm_num)]
    have w814361 : 0 < g.β := by linarith
    have w036682 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [w332491]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := w036682
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr w814361])
  let w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (w585325 x y hxy i.1, i.2)
      w321324 := fun _ => (hK.1 _).1
      w877958 := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
      w056814 := w056814
      w163821 := w106705
      w288613 := w568160
      int := hint
      w938749 := w328243
      eq := heq
      X := X x
      T₀ := fun o γ => X γ.1 o
      T₁ := X y
      w630560 := w882551
      w590745 := w595072
      w405995 := w263571 hX hxy
      U := w097735 X x y
      w154405 := fun i => w991810 hU i
      w459856 := fun γ _ _ h => congrFun h γ
      w380393 := fun _ _ _ h => h
      w725041 := w776178
      w290250 := w290250
      w868008 := ⟨hQ, (w175726 K hc (hK.2 x)).2⟩ }
  refine ⟨w696289, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end w883580.Field.v690086.w993584.w323032.w426546
