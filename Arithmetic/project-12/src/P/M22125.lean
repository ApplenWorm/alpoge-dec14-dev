import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w311924 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have w713276 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 w713276)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem w533089 : w337311 := by
  intro w763812 w803123 w265442 w977455 A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨w101291, -, -, -, w491173, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012, -, -, -, -,
    w532858, -, w821163, -⟩ := w763812.var
  obtain ⟨-, -, -, -, -, -, w848975, -⟩ := w763812.w946033
  have w072722 := w803123 K dep τ hN hS
  have sl := w265442 K dep τ hN hS
  have hπ : 0 < K.π := hN.w987722.1
  have w651147 : w931289 (R.Z ∘ Sum.inr) (v115716 K dep ∘ Sum.inr) 0 :=
    w101291 R.Z (v115716 K dep) 0 R.w024166 Function.Embedding.inr
  obtain ⟨B, hB, w264725⟩ := (w977455 K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (v115716 K dep ∘ Sum.inr) 1 w651147
    (fun α => (w072722.size (.inr α)).2) w072722.card.2.2).1
  have w122445 : w932892 (fun β ω => v987712 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (v929462 K dep τ β) ω) (w060389 g R.F)
      (K.π / 4) :=
    w532858 _ _ _ (w491173 _ _ _ hoff fun β v => v (v929462 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP w982678 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have w158248 : P ≠ q := fun e => w982678 (e ▸ Finset.mem_insert_self q B)
  have w513522 : P ∉ B := fun h => w982678 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, w636585⟩ := w264725 P hP w513522
  obtain ⟨E, hE, hind⟩ := w848975 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.w993046 α) R.w821279 w636585
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := w311924 w158248 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : w036615 dep → (w001217 K dep → ℤ) → ℤ := fun β => (sl.w502971 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : w080701.w063112.w934409 R.I → w001217 K dep → ℤ := fun c x => R.Z (.inl x) (v973109 R.I c)
  let w : w536022 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ v153280 K τ (G.w036615.v153197 α.1)
  let s : w080701.w063112.w934409 R.I → w536022 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : w080701.w063112.w934409 R.I → (w536022 dep → ZMod ((P : ℕ) ^ n)) ≃ (w536022 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  let E₁ : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n) := fun α ω => e (w080701.w886509 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((v987712 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (v929462 K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.w502971 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (w080701.w886509 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => w080701.w063112.w977548 (R.w279447 x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (w080701.w886509 R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (w080701.w886509 R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((v987712 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (v929462 K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (v929462 K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (w080701.w886509 R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have w371426 : w395727 ((P : ℕ) ^ n) (fun β ω => v987712 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (v929462 K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have w463963 : w395727 ((P : ℕ) ^ n) (w060389 g R.F) E₁ (K.π + K.π / 4) := w350770 _ _ _ E₁ K.π (K.π / 4) w371426 w122445
  have hloc : ∀ β, Loc (w060389 g R.F β) := fun β => (R.w024166.1 (v929462 K dep τ β)).w205776 g
  have w530396 := w650012 _ (w060389 g R.F) E₁ _ w463963 hloc g⁻¹
  have w266882 : w060389 g⁻¹ (w060389 g R.F) = R.F := by
    funext β
    show w205776 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [w266882] at w530396
  refine ⟨fun α => w205776 g⁻¹ (E₁ α), w821163 _ _ _ _ _ w530396 (by linarith), ?_⟩
  have hfix : (fun ω α => w205776 g⁻¹⁻¹ (w205776 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show w205776 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end w439130.E.w816080
