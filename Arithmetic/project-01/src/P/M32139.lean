import P.M39165
import P.M28239
import P.M68225
import P.M31305
import P.M10255

noncomputable section
namespace w439130.w906888.w487073.w451509.w855599
open MvPolynomial NumberField Module w439130.V
open w439130.V.v801307 (specialize)
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w454415 (w721313 w815197 w522420)
open w439130.V.w618655.v074912.w466299 (w996726 w248387 w586498)
open w439130.V.w618655.w798481.w134627 (w903527)
open w439130.V.v801307.w739217 (w380003 w071000)

variable {γ α β σ μ : Type}

def w824710 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ v409706 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem w878584 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (w824710 den num e E mon q) =
      w101214 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : v409706 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have w081924 : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have w462571 : ∀ (P : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have w313712 : specialize c (1 : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [w824710, w101214, hsub, hmul, hX, w380003]
  · simp only [w824710, w101214, hsub, w081924, hmul, w462571, w313712, hX, w380003]
  · simp only [w824710, w101214, hsub, w081924, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ v409706 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      w071000]
    simp

theorem w002415 {τ : Type} : v992012 0 (1 : MvPolynomial τ ℤ) := by
  have h := w522420 (τ := τ) 0
  simpa using h

theorem w266155 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : v992012 g P) (m : ℕ) :
    v992012 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (w002415 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact w248387 ih hP

theorem w595856 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : v992012 g den) (hnum : ∀ l, v992012 g (num l))
    (hE : E ≤ g) (w295639 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    v992012 (g * g + g + 4) (w824710 den num e E mon q) := by
  have w109029 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [w824710]
    exact w586498 (by omega) (w815197 (w248387 (w903527 _ hden) (w721313 _))
      (w586498 (by omega) (w903527 _ (hnum l))))
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ v409706 α β μ))
      (w266155 (w903527 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := w996726 (w586498 (Nat.zero_le (1 + g * E)) w002415) h1
    exact w586498 (by omega) (w815197 (w586498 (by omega : 1 ≤ 1 + g * E + 1) (w721313 _)) h2)
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ v409706 α β μ))
      (w903527 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (w522420 (mon i)))
    have h2 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ v409706 α β μ))
      (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ v409706 α β μ))
    have h3 := w996726 (w586498 (by have := w295639 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (w586498 (by omega : 1 + 1 ≤ g + 1) h2)
    exact w586498 (by nlinarith) (w815197 (w586498 (by omega : 1 ≤ g + 1 + 1) (w721313 _)) h3)

theorem w420577 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem w089307 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    w370835 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold w370835 w439130.v023688
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem w983281 {p : ℕ} [Fact p.Prime] {x : v608917 p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end w439130.w906888.w487073.w451509.w855599
