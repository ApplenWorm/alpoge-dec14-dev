import P.M33132
import P.M81933

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (lead w255620)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def w120622 (d : w329416 F s r) (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.v074912 g ∧ w588642 𝓛 c d.x V A ∧ (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ w282082 d.x V (d.J / k) ∧
  (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  w620987 d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S ∧
  w846055 d.x V (fun w => w633279 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = v538031 0 2 g

def w364175 (d : w329416 F s r) (g : ℕ) (ch : w486665 s r φ) : Prop :=
  (∀ f, (ch.shape f).w225876 d.W) ∧
  (∀ κ, κ.w225876 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ v538031 0 2 g * ht (d.x ch.l₁)

def v115335 (d : w329416 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def w329416.w464261 (d : w329416 F s r) [Fintype φ] (ch : w486665 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w546580 ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)))
end Hyp

def w221259 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    w329416 F s r → ℕ → ℕ → ℕ → w486665 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : w329416 F s r)
    (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : w486665 s r φ), w120622 d k θ g 𝓛 c V A S → w364175 d g ch → P F s r φ d k θ g ch S

def w660634 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : w329416 F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = w587613 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.v761929 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def w331427 : Prop := w575420 → w332159 (v538031 0 1) → w221259
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.w758493 ch).w626514 d.W d.T θ (v538031 0 2 g)

def w933053 : Prop := v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.w758493 ch).w077896 (d.v157218 ch e) d.D d.W d.T e d.t

def w780491 : Prop := v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.w758493 ch).v502187 (d.v157218 ch e) (· ≠ 0)

def w595611 : Prop := w575420 → w332159 (v538031 0 1) → v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.w758493 ch).v960255 (d.v157218 ch e) (ht · ≤ v538031 0 2 g * d.J)

def w315998 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : w329416 F s r) (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : w486665 s r φ), w120622 d k θ g 𝓛 c V A S →
  w364175 d g ch → ∀ e i, v064536 (fun i => subst c (𝓛.ρ i)) (d.v157218 ch e) i = 0

def w874957 : Prop := w255620 → v628191 → w221259
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.w758493 ch).v493246 (d.v157218 ch e) j (d.w546580 ch w) i) ≤ 1

def w220652 : Prop := w255620 → v628191 → w221259
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.w758493 ch).v493246 (d.v157218 ch e) j (d.w074855 ch w) i) ≤ 1

def w055978 : Prop := w255620 → v628191 → w221259
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), v115335 d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.w220600 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * w697787 F)) ≤ d.w464261 ch j

def w515276 : Prop := w221259 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.w220600 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * w697787 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.w316019 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.v440608 j * d.w220600

def w483049 : Prop := w255620 → v628191 → w055978 → w515276 → w361406 →
  w221259 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ w136331 ((d.v157218 ch e).β (some j)) (d.w546580 ch) (d.w074855 ch)

def w860843 : Prop := w014904 → w221259 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ w136331 ((d.v157218 ch e).β none) (d.w546580 ch) (d.w074855 ch)

def w075433 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField w439130.V.v817492 w439130.v274497
open w439130.One (w255620)

theorem w313323 (hz : w199031) (hh : w982268)
    (hb : w075433) (hfc : w660634) (hn : w331427) (hfi : w933053)
    (hu : w780491) (he : w595611) (hrel : w315998) (hinf : w874957)
    (hfin : w220652) (w936555 : w483049) (hg : w055978) (hm : w515276)
    (hx : w361406) (w890221 : w860843) (w615261 : w014904) : w057685 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u w568087 κ₁ S ν L hk hs hK w432260
    w602375 hKW hθ hT w948687 hL w552858 w513829 hxJ w401429 w070712 w459355 w159613 w862522
  obtain ⟨w105152, hsg, w632629⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK w602375 hKW hT w948687 w513829
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg w632629 (Nat.cast_nonneg _)) w552858.ne_zero w552858.dual)
      w401429
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs w105152 hsg w552858 w070712 w513829 w401429
  let d : w329416 F s r := ⟨K, D, W, T, y, v538031 0 2 g, J, x, ν, L, u, w568087, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V w552858.ne_zero w552858.dual w159613.1
  obtain ⟨φ, hφ, κ, τ, hcard, w068746, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have w468858 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : v088177 (Fin s ⊕ Fin r)).w225876 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have w713276 : Nonempty φ := ⟨(hsurj _ w468858 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : v088177 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.w225876 W then (hsurj κ' h τ').choose else Classical.choice w713276
  let ch : w486665 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : w120622 d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, w432260, w602375, hKW, hθ, hT, w948687, hL, w552858, w513829, hxJ, w401429, w070712, w459355, w159613, w862522,
      rfl⟩
  have hc : w364175 d g ch := by
    refine ⟨w068746, fun κ' h τ' => ?_, hπ, hl₁⟩
    have w394419 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.w225876 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [w394419]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.w758493 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.v157218 ch e, d.w546580 ch, d.w074855 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact w890221 w615261 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact w936555 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end w439130.w078010

end

namespace w439130.w078010
open w439130.V.v817492

def w983436 : Prop := w575420 → w515276

end w439130.w078010

namespace w439130.w078010
open w439130.V.v817492

def w561054 : Prop := w575420 → w874957

def w328799 : Prop := w575420 → w055978

def w034885 : Prop := w575420 → w483049

end w439130.w078010

namespace w439130.w078010

theorem w709396 (hz : w199031) (hh : w982268)
    (hb : w075433) (hfc : w660634) (hn : w331427) (hfi : w933053)
    (hu : w780491) (he : w595611) (hrel : w315998) (hinf : w561054)
    (hfin : w220652)
    (w936555 : w034885) (hg : w328799) (hm : w983436) (hx : w361406)
    (w890221 : w860843) (w615261 : w014904) : w057685 := fun hF =>
  w313323 hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (w936555 hF) (hg hF) (hm hF) hx w890221 w615261 hF

end w439130.w078010

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w351061 (ht w647290)

def w891780 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      w067547 B k

def w558521 : Prop := ∀ r n : ℕ,
  w891780 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def w377180 : Prop := w155274 → w575420 → w634614 → (∀ d, w336088 d (v538031 d
  3)) →
  w111832 → w151413 → w558521

theorem w466731 (h : w558521) : w754962 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [w067547, w836812, discr_rat] using this

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.w906888.w487073
  w439130.v274497
open w351061 (ht w647290)

def w694436 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def w903182 (d L : ℕ) : ℕ := v538031 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def w821661 (d n L : ℕ) : ℕ := w281435 (w439130.One.w006416 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def w057651 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => v538031 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ w821661 d n L * (w903182 d L + 1) ^ (d + 1) *
      w057651 d n s (L + w694436 d)

def w799444 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ w821661 d n L) (w799444 d n s (L + w694436 d))

def w700055 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : v963597 σ r) (g g' : ℕ), g ≤ g' → 𝓛.v074912 g →
  𝓛.v074912 g'

def w732270 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : v963597 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.v074912 0 ∧ v319926 c = 1 ∧ ∀ a, w960950 𝓛 c a

def w376003 : Prop := ∀ d b : ℕ, b ≤ v538031 d 3 b

def w012988 : Prop := ∀ d b b' : ℕ, b ≤ b' → v538031 d 3 b ≤ v538031 d 3 b'

def w312853 : Prop := ∀ d L : ℕ, (w903182 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + w694436 d)

def w189600 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.v074912 (2 ^ 2 ^ L) → w960950 𝓛 c (w913974 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ w481695 x₀ →
  (2 ^ 2 ^ w821661 d n L : ℕ) * (v319926 c + w067547 (2 ^ w821661 d n L) k) ≤
    ht x₀ →
  ∃ (w172253 : v963597 (Fin d) 0) (c' : w172253.γ → k), w172253.s = s ∧ w172253.v074912 (2 ^ 2 ^ (L + w694436 d)) ∧
    w960950 w172253 c' (w913974 k d x₀) ∧ v319926 c' ≤ ((w903182 d L + 1) ^ (d + 1) : ℕ) *
      v319926 c

def w864028 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.v074912 (2 ^ 2 ^ L) → w960950 𝓛 c (w913974 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ w481695 x₀ →
  (w057651 d n s L : ℝ) * (v319926 c + w067547 (w799444 d n s L) k) ≤ ht x₀ → False

def w085940 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ w481695 x₀ ∧ Y < ht x₀

def w906187 : Prop := ∀ r n : ℕ,
  w891780 r n (2 * w057651 r n r (r + n + 2)) (w799444 r n r (r + n + 2))

def w522788 : Prop := ∀ d n s L : ℕ,
  w057651 d n s L ≤ 2 ^ 2 ^ (w821661 d n (L + (s + 1) * w694436 d) + s + 2)

def w784114 : Prop := ∀ d n s L : ℕ, w799444 d n s L ≤ 2 ^ w821661 d n (L + s *
  w694436 d)

def w637763 : Prop := ∀ d n : ℕ, 1 ≤ d →
  w821661 d n (d + n + 2 + (d + 1) * w694436 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def w401232 : Prop := w575420 → w376003
def w215125 : Prop := w575420 → w012988
def w242755 : Prop := w575420 → w312853
def w046173 : Prop := w155274 → w634614 → w151413 → w376003 → w312853 →
  w700055 → w189600
def w562379 : Prop := w155274 → w376003 → w189600 → (∀ d, w336088 d (v538031 d 3)) →
  w111832 → w864028
def w121342 : Prop := w155274 → w732270 → w700055 → w085940 →
  w864028 →
  w906187
def w355583 : Prop := w012988 → w312853 → w522788
def w710874 : Prop := w155274 → w906187 → w522788 → w784114 →
  w637763 →
  w558521

end w439130.w078010

end
