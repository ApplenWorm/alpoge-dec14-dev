import P.M69566

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
  w439130.V.v801307
open w439130.v896959 (w168457 w627752)

def w906762 : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, w168457 (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        w094033 κ L y

end w439130.v262029.w487073.w836271

end

end

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
  w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

def w014311 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (w021680 c x g)

def w177875 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    w445050 p K n (β := β) den ≠ 0

end w439130.v262029.w487073.w836271

end

end

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial NumberField Module w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

namespace w975306

variable {F : Type} [Field F] [NumberField F]

theorem w195207 : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, NumberField.house]

theorem w535460 (w727006 : w291650) (n : ℕ) : w168457 (n : 𝓞 F) = v023688 n := by
  simpa using ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem w555382 (w727006 : w291650) : w168457 (1 : 𝓞 F) = 0 := by
  simpa [v023688] using w535460 (F := F) w727006 1

theorem w755273 (w727006 : w291650) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    w168457 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, w168457 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w555382 w727006]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((w727006 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem w200685 (w727006 : w291650) (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  simpa using w755273 w727006 (Finset.range n) (fun _ => x)

theorem w238956 (w727006 : w291650) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, w168457 (y j) ≤ B) : w168457 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (w755273 w727006 _ _).trans (Finset.sum_le_sum fun j _ =>
    (w200685 w727006 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem w119883 (w727006 : w291650) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w168457 (g i) ≤ B) : w168457 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w195207, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((w727006 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (w168457 (g a)) (w168457 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem w177862 (w727006 : w291650) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, w168457 (A i j) ≤ B) :
    w168457 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have w220495 : ∀ π : Equiv.Perm μ, w168457 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : w168457 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (w755273 w727006 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((w727006 F).2 _ 0).2.2.1]
  refine (w119883 w727006 _ _ (by positivity) fun π _ => w220495 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end w975306

end w439130.v262029.w487073.w836271

end

end

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial NumberField
open w439130.v896959 (w168457)

namespace w906762

theorem w195207 {F : Type} [Field F] [NumberField F] : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, NumberField.house]

theorem w309591 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (w295639 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, w295639.ne hi]
  · simp

theorem w140418 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end w906762

open w906762 in
theorem w609331 : w906762 := by
  intro σ μ _ κ mon w295639 w795580 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← w309591 mon w295639 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (w795580 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [w309591 mon w295639 c b]
      exact hc b
    · push Not at ha
      rw [w140418 mon c a ha, w195207]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end w439130.v262029.w487073.w836271

end

end

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial w439130.V.v801307
open w439130.V (w021680)

theorem v248566 : w014311 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, w021680]
  | add p q hp hq => simp only [specialize, w021680, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, w021680, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end w439130.v262029.w487073.w836271

end

end

section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w177875

theorem w408621 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem w989180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((w092630 p K (fun a => w317477 p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [w092630, coe_eval₂Hom, w408621, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, w408621]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [w317477, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end w177875

open w177875 in
theorem w921132 : w177875 := by
  intro p _ K _ n α β den x hn hx w640775
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) w640775
  rw [w445050, map_pow, w989180 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end w439130.v262029.w487073.w836271

end

end
