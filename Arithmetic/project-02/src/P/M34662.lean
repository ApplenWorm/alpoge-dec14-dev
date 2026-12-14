import P.M89658
import P.M40766
import P.M15258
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

def w135147 (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end w608936

theorem w533089 : w337311 := by
  intro w869096 hNames w803123 w265442 w460165 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨w101291, -, -, -, w491173, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012,
    -, -, -, -, w532858, -, w821163, -⟩ := w730737
  have w848975 : v234420.w834185 := v234420.w727035.w648824.w129281 w730737
  have w072722 := w803123 K dep τ hN hS
  have sl := w265442 K dep τ hN hS
  have hπ : 0 < K.π := hN.w987722.1
  have w080626 := w080701.w063112.w866709
  have card : Fintype.card (w536022 dep) ≤ K.Q ^ 60 :=
    w072722.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.w118401]) (by norm_num))
  have w811029 := ((w460165 K hN).1 _ _ 1 (w101291 R.Z _ 0 R.w024166 ⟨fun α : w536022 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have w630616 := ((w460165 K hN).1 _ _ 1 (w101291 _ _ 0 R.w495615 (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : w536022 dep × K.C → v936915 := fun β ω => v987712 (w812860 (w318681 K dep τ u)) R.Z (v929462 K dep τ β.1, β.2) ω
  have w122445 : w932892 L (w060389 g R.F) (K.π / 4) :=
    w532858 _ _ _ (w491173 _ _ _ hoff fun (β : w536022 dep × K.C) v => v (v929462 K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = w318681 K dep τ u (fun x => R.Z (x, ∅) ω) (v929462 K dep τ α) := fun _ _ => by
    simp [L, v987712, w812860]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.w953472 1 _
  refine (w869096 K.S).mono ((w869096 K.S).ne q) le_rfl fun P hP w158248 => ?_
  obtain ⟨S₀, w209012⟩ := w630616 P hP
  obtain ⟨S, J, hS₁, w903079, w750049⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.w821279.mono_left R.side.1).symm⟩) w209012
  rw [Finset.disjoint_union_left] at w903079
  obtain ⟨E₀, w636585⟩ := w811029 P hP
  obtain ⟨E, hE, hind⟩ := w848975 _ _ (R.I ∪ J) R.I' E₀ _ R.w993046 (Finset.disjoint_union_left.2 ⟨R.w821279, w903079.2.symm⟩) w636585
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := w608936.w311924 w158248 n
  choose fs w596599 using sl.w502971 u
  let e : w080701.w063112.w934409 (R.I ∪ J) → (w536022 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (w536022 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.w036615.v153197 α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (v973109 (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  generalize w371426 : (fun ω => e (w080701.w886509 (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (v973109 (R.I ∪ J) (w080701.w886509 (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => w080701.w063112.w977548
            ((R.w279447 x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, w596599, ← w371426, ← hY]
      simp [e, u, h]
    · rw [L₀, ← w371426]
      exact h _
  have w623488 : w080701.w704569 (fun ω l => S l ω) (w080701.w886509 (R.I ∪ J)) := fun _ _ e => funext fun l =>
    w945478 ((w750049 l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : w536022 dep × K.C → w131897 → ZMod ((P.1 : ℕ) ^ n) := fun l ω => w608936.w135147 _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : w395727 ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨w080701.w063112.w523873 (w080701.w250976.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) w623488⟩)
      (w608936.w135147 _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, w608936.w135147] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have w463963 := w350770 _ _ _ H _ (K.π / 4) hH w122445
  have hloc : ∀ β, Loc (w060389 g R.F β) := fun β => (R.w024166.1 (v929462 K dep τ β.1, β.2)).w205776 g
  have w530396 := w650012 _ (w060389 g R.F) H _ w463963 hloc g⁻¹
  have w266882 : w060389 g⁻¹ (w060389 g R.F) = R.F := by
    funext β
    change w205776 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [w266882] at w530396
  refine ⟨fun l => w205776 g⁻¹ (H l), w821163 _ _ _ _ _ w530396 (by push_cast; linarith), _,
    w080701.v908891 E₁ (w080701.w886509 (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (w945478 ((w080626 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (w945478 ((w080626 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).v084743
      (w080701.w188743 (w080626 _) (w080626 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have w176867 : w746031 J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 w903079.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show w205776 g (w205776 g⁻¹ (H l)) = H l from congrArg (w205776 · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (w608936.w135147 _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (w176867.w238273 (w750049 s)) ω))

end w439130.w906888.w682013.v992012
