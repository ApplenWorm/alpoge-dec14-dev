module
public import P.M97464
public import P.M09036
public import P.M94233
public import P.M91323
public import P.M21008
public import P.M17154
public import P.M21587
public import P.M22301
public import P.M20672
public import P.M24221

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w618230

variable {w : w178017 L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev v632250 (N : κ → ℕ) (w534867 : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => w534867

instance w508897 (N : κ → ℕ) [∀ α, NeZero (N α)] (w534867 : ℕ) [NeZero w534867] : ∀ γ, NeZero (v632250 N w534867 γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero w534867)

def v993887 {N : κ → ℕ} {w534867 : ℕ} (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (Z : w131897 → w778835 w.D w534867) :
    ∀ γ, w131897 → w778835 w.D (v632250 N w534867 γ)
  | .inl α => w046264 α
  | .inr _ => Z

def w465115 (N : κ → ℕ) (w534867 : ℕ) : ((∀ α, w778835 w.D (N α)) × w778835 w.D w534867) ≃ ∀ γ, w778835 w.D (v632250 N w534867 γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem w719642 {N : κ → ℕ} [∀ α, NeZero (N α)] {w534867 : ℕ} [NeZero w534867] {w046264 : ∀ α, w131897 → w778835 w.D (N α)}
    {Z : w131897 → w778835 w.D w534867} (h : w369767 fun o => ((fun α => w046264 α o), Z o)) : w369767 fun o γ => v993887 w046264 Z γ o := by
  have h' := w063112.w523873 h (w465115 (w := w) N w534867)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end w618230

theorem w950838 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.w668408 N)
      (hN' : K.U.w668408 N'), (∀ α, K.w677233 (N α)) → (∀ α, K.w677233 (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (w415331 : ∀ α, w131897 → w778835 w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (w415331 α) (w046264 α)) →
    ∀ (w534867 : ℕ) [NeZero w534867] (Z : w131897 → w778835 w.D w534867), K.w677233 w534867 → w534867 * K.Γ ≤ 2 * N α₀ →
      w369767 (fun o => ((fun α => w046264 α o), Z o)) → w369767 (fun o α => w415331 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      v780494 (fun o => w.w623945 1 (w415331 α₀) o ≠ w.w623945 1 (w046264 α₀) o + m * w.w623945 1 Z o) ≤ sc.τ / 4 →
      dist (w.w420401 p (K.U.w978769 N' hN' w415331)) (w.w420401 p (K.U.w978769 N hN w046264)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := w785946 hH
  refine ⟨c₂, fun c hc cF w sc g w465045 σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' w046264 w415331 w068228 w534867 _ Z w712974 w990699 hU hU'
    m hm w371883 hpr => ?_⟩
  let w340002 : κ ⊕ Unit → ℕ := w618230.v632250 N w534867
  let w740071 : κ ⊕ Unit → ℕ := w618230.v632250 N' w534867
  let X : ∀ γ, w131897 → w778835 w.D (w340002 γ) := w618230.v993887 w046264 Z
  let X' : ∀ γ, w131897 → w778835 w.D (w740071 γ) := w618230.v993887 w415331 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : w369767 fun o γ => X γ o := w618230.w719642 hU
  have w161208 : w369767 fun o α => w046264 α o := w063112.w812984 (E := fun o α => w046264 α o) (E' := Z) hU
  have w815779 : ∀ γ, w369767 (X γ) := (w834876.1 hX).1
  have w244651 : ∀ γ, w369767 (X' γ) := by
    rintro (α | _)
    · exact (w834876.1 hU').1 α
    · exact w063112.w949131 (E := fun o α => w046264 α o) (E' := Z) hU
  have w132871 : (100 : ℝ) ≤ w465045 := K.w509209
  have w857782 : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have w236722 : sc.T ^ c ≤ g.β := K.w654594.1.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w236722
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.w751549).le K.w654594.1.1.2
    positivity
  have hQ : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x := by
    show (w534867 : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ w465045 ^ 3 := pow_le_pow_left₀ (by norm_num) w132871 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ w195375
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * w465045 ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * w465045) ^ 3 = g.β * (g.β ^ 2 * w465045 ^ 3) := by ring
      have := K.w950682
      rw [e] at this
      nlinarith [g.w751549]
    have h := (Nat.cast_le (α := ℝ)).2 w990699
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) w534867, pow_nonneg (le_trans zero_le_one w857782) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ w465045 ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : w465045 ≤ w465045 ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.w702867 w340002 _ := w892468.w524081 K w340002 (by rintro (α | _); exacts [hS α, w712974])
  have hK' : K.w702867 w740071 _ := w892468.w524081 K w740071 (by rintro (α | _); exacts [hS' α, w712974])
  obtain ⟨lo, hi, hlo, w475534, hhi, w775088, w200351⟩ := w171778.w180387 K α₀
  obtain ⟨w696289, w886503⟩ := w323032.w908485 K K.w362752 (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.w751549.le (one_le_pow₀ w857782)) (w323032.w014982 w200351)
    (w323032.w150886 w200351 w857782 hlo le_rfl (Or.inr rfl)) (w323032.w667492 w200351)
  have w054873 := w323032.w414789 w886503 w200351
  obtain ⟨C, hCf, w742565, c₀, ul, w355501, hcard, -, w364377, hinj, hneg, w115161⟩ := w888826.w174603 K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.w654594 _ _ _ _ _ w696289 {σ • m} (by simp) p lo hi hlo w475534 hhi w054873 C
    (by rw [← hcard]; exact w775088) c₀ ul w355501 hcard w364377 (by rw [w886503.1]; exact hinj)
    (by rw [w886503.1]; exact hneg) w115161
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) w340002 Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', w827815, -⟩ := K.good (κ ⊕ Unit) w740071 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.v749107 X = K.U.w978769 N hN w046264 := hΛ X w161208
  have e₁ : Λ'.v749107 X' = K.U.w978769 N' hN' w415331 := w827815 X' hU'
  have hx := w323032.w511693 K hK hX w886503 Λ (X x) (w815779 x)
  rw [Function.update_eq_self] at hx
  have hx' := w128946.w167434 K hK hX w886503 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' w244651
    (by rintro (α | _) h; exacts [w068228 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.w696289.V none o = w.w623945 1 (w046264 α₀) o := fun o => by
    show w.w623945 1 D.w696289.X o = _
    rw [w886503.2.2.1]
    rfl
  have w463475 : ∀ o, D.w696289.V (some (.inr ())) o = w.w623945 1 Z o := fun o => by
    show w.w623945 1 (D.w696289.U (.inr ())) o = _
    rw [w886503.2.2.2.2.2.1]
    rfl
  have key := w011189.w412318 D m (by rw [w886503.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [w886503.1]; exact hm) w371883 (w.w623945 1 (X x)) (w.w623945 1 (X' x)) (by exact (w815779 x).1.comp fun q => w136914 (w.v072991 1) q)
    (by exact (w244651 x).1.comp fun q => w136914 (w.v072991 1) q)
    (by
      have hA : ∀ o, ¬ (w.w623945 1 (X x) o ≠ D.w696289.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : v780494 (fun o => w.w623945 1 (X x) o ≠ D.w696289.V none o) = 0 := w063112.w030168 hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, w463475]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end w883580.Field.v690086.w993584
