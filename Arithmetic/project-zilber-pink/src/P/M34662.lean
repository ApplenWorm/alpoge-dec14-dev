import P.M89658
import P.M40766
import P.M77512
import P.M45569

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 w439130.E
open w439130.E.w816080 (v987712)
open w439130.G (w036615 w536022)

namespace w608936

theorem w311924 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have w713276 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 w713276)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end w608936

theorem w533089 : w337311 := by
  intro w869096 w803123 w265442 w460165 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨w101291, -, -, -, w491173, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012,
    -, -, -, -, w532858, -, w821163, -⟩ := w730737
  have w848975 : v234420.w834185 := v234420.w727035.w648824.w129281 w730737
  have w072722 := w803123 K dep τ hN hS
  have sl := w265442 K dep τ hN hS
  have hπ : 0 < K.π := hN.w987722.1
  let e₀ : w536022 dep × K.C ↪ w529675 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have w651147 : w931289 (R.Z ∘ e₀) (K.v687841 (v115716 K dep ∘ Sum.inr)) 0 :=
    w101291 R.Z (K.v687841 (v115716 K dep)) 0 R.w024166 e₀
  have w887369 := ((w460165 K hN).2 (R.Z ∘ e₀) (v115716 K dep ∘ Sum.inr) w651147 w072722.card.2.2).1
    (fun α => (w072722.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : w536022 dep × K.C → v936915 := fun β ω => v987712 (w038678 (w318681 K dep τ u)) R.Z (v929462 K dep τ β.1, β.2) ω
  have w122445 : w932892 L (w060389 g R.F) (K.π / 4) :=
    w532858 _ _ _ (w491173 _ _ _ hoff fun (β : w536022 dep × K.C) v => v (v929462 K dep τ β.1, β.2))
  change K.S.w953472 1 _
  refine (w869096 K.S).mono ((w869096 K.S).ne q) le_rfl fun P hP w158248 => ?_
  obtain ⟨E₀, w636585⟩ := w887369 P hP
  obtain ⟨E, hE, hind⟩ :=
    w848975 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.w993046 α.1 α.2) R.w821279 w636585
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    w608936.w311924 w158248 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : w036615 dep → (w001217 K dep → ℤ) → ℤ := fun β => (sl.w502971 u β).choose
  let Y : w080701.w063112.w934409 R.I → K.C → w001217 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (v973109 R.I c)
  let w : w536022 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ v153280 K τ (G.w036615.v153197 α.1.1)
  let s : w080701.w063112.w934409 R.I → w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : w080701.w063112.w934409 R.I →
      (w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  let E₁ : w536022 dep × K.C → w131897 → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (w080701.w886509 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.w502971 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (w080701.w886509 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => w080701.w063112.w977548 (R.w279447 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (w080701.w886509 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (w080701.w886509 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((w318681 K dep τ u (fun α => R.Z (α, I) ω) (v929462 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (w080701.w886509 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have w371426 : w395727 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have w463963 : w395727 ((P.1 : ℕ) ^ n) (w060389 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    w350770 _ _ _ E₁ _ (K.π / 4) w371426 w122445
  have hloc : ∀ β, Loc (w060389 g R.F β) := fun β => (R.w024166.1 (v929462 K dep τ β.1, β.2)).w205776 g
  have w530396 := w650012 _ (w060389 g R.F) E₁ _ w463963 hloc g⁻¹
  have w266882 : w060389 g⁻¹ (w060389 g R.F) = R.F := by
    funext β
    change w205776 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [w266882] at w530396
  refine ⟨fun α => w205776 g⁻¹ (E₁ α), w821163 _ _ _ _ _ w530396 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => w205776 g ((fun α => w205776 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change w205776 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end w439130.w906888.w682013.v992012
