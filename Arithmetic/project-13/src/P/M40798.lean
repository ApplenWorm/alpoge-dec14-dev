import P.M54382
import P.M18404
import P.M55066

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w351061 (ht)
open w439130.w966260.Core (v827334)
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.w618655 (v992012 w332159 w855058)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def w274498 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * w067547 (G y) F ≤ J →
    w509073 F ι κ n s k ((k + 2) ^ G y) J

def w225078 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), w067547 (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) → M ≠ 0 → w370835 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), IsUnit (σ M) ∧ k < p ∧
      w546075 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def w026081 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → v992012 g den →
  (∀ l, v992012 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w505932 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * w370835 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k < p → IsUnit (s M) →
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w978890 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → v992012 g den →
  (∀ l, v992012 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w505932 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ w370835 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k < p → IsUnit (s M) →
      v861911 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w686262 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.v961944 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, w094771 I c → w393499 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → w618655.v477383.w420545 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ w451509.w649349 𝒜 I e (G g) δ C r ρ

def w517102 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : v827334 γ s Φ Unit) I (𝒞 : v995985 Φ η ψ ζ) (n g Q : ℕ), v225906 g 𝓜 I → 𝒞.v074912 g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, w094771 I c → w037331 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * w067547 (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → w094771 I c →
    v621234.w884527 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.v493246 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.v493246 v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * w136331 (𝒞.w464261 v u) f₀ f₁ → w739731 (G g) (J / (Q + 1)) t

def w176732 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  v033979.w213642 (fun F _ _ ι κ _ _ => w509073 F ι κ) (v033979.w397788 n) n b (v033979.w589510 n b)

def w070302 : Prop := w176732 → w426908 w274498
def w861386 : Prop := w426908 w451509.w369845 ∧ w426908 w451509.w615660 ∧ w426908 w451509.w583528
def w455966 : Prop := w155274 → ∀ a G G', v155653 a G G' → w274498 G → w225078 G'
def w544675 : Prop := w155274 → w668615 → ∀ a G G', v155653 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  w225078 G → w451509.w615660 G → w451509.w369845 G → w618655.v477383.w709533 G → w026081 a G'
def w434309 : Prop := w155274 → ∀ a G G', v155653 a G G' → w618655.v477383.w338079 G →
  w618655.v477383.w709533 G → w026081 a G → w978890 a G'
def w100131 : Prop := w155274 → w053831 → ∀ a G G', v155653 a G G' → w978890 a G →
  w451509.w583528 G → w618655.v477383.w341158 G → w791046 G → w618655.v477383.w709533 G → w332159 G →
  w686262 a G' (· = 1)
def w469761 : Prop := w155274 → w451509.w080762 → ∀ a G G', v155653 a G G' → w618655.v477383.w029875 G →
  w618655.v477383.w923546 G → w058917 a G → w686262 a G (· = 1) → w686262 a G' fun _ => True
def w312931 : Prop := w155274 → v756704.w124178 → ∀ a G G', v155653 a G G' → w254375 a G →
  w046860 G → (w686262 a G fun _ => True) → w517102 a G'

structure w066070 : Prop where
  w166170 : w070302
  field : w861386
  wide : w455966
  w652370 : w544675
  w729032 : w434309
  w129731 : w100131
  cover : w469761
  formula : w312931

variable {a} in
theorem w414392 (s : w066070) (w166170 : w176732) (w630835 : w155274) (cancel : w668615)
    (denominator : w053831) (lifts : w451509.w080762) (sizes : v756704.w124178) (w727006 : w575420)
    (w127987 : w275595) (height : w426908 w332159) (w156835 : w426908 w618655.v477383.w709533)
    (w378697 : w426908 w618655.v477383.w338079) (w215121 : w426908 w618655.v477383.w341158) (input : w426908 w791046)
    (weights : w426908 w618655.v477383.w029875) (base : w426908 w618655.v477383.w923546) (cover : w426908 w046860)
    (w833226 : w058917 a (v538031 a 5)) (family : w254375 a (v538031 a 6)) :
    w855058 (v538031 a 7) (w517102 a) := by
  have up : ∀ i, v155653 a (v538031 a i) (v538031 a (i + 1)) := fun _ => w647303 w727006 (Nat.lt_succ_self _)
  have leaf : ∀ {P}, w426908 P → ∀ j, P (v538031 a (j + 1)) := fun h j => h a _ _ (w647303 w727006 j.succ_pos)
  have w609506 : ∀ b Q, v538031 a 2 (b + Q) ≤ (Q + 2) ^ v538031 a 2 b := fun b Q => by
    have := w127987 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.w652370 w630835 cancel a _ _ (up 2) w609506
    (s.wide w630835 a _ _ (up 1) (leaf (s.w166170 w166170) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf w156835 1)
  have w425014 := s.w129731 w630835 denominator a _ _ (up 4) (s.w729032 w630835 a _ _ (up 3) (leaf w378697 2) (leaf w156835 2) st)
    (leaf s.field.2.2 3) (leaf w215121 3) (leaf input 3) (leaf w156835 3) (leaf height 3)
  exact fun _ h => s.formula w630835 sizes a _ _ (w818837 w727006 h) family (leaf cover 5)
    (s.cover w630835 lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) w833226 w425014)

end w439130.v274497
