import P.M06603
import P.M11438

noncomputable section
namespace w439130.v861911
open w313156 w351061 NumberField Height MvPolynomial Module V V.v878938

def w495671 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    w544777 Λ x v p.1.1 p.1.2

def w500735 (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.v724991 x v → good F x → S.w536890 e x ∨
      w495671 S Λ x v ≤ ∑ s, w485692 S.β x (S.β (.inl s)) + ε * ∑ k, w485692 S.β x k + w743146 S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def w155855 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), w500735 S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, w017512 True 𝒟 e (fun n d => a + b * C n d) C

def w204116 : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.w892719 lead → w500735 S Λ 𝒟 a b ε fun _ _ x => S.w192684 lead x) →
    w500735 S Λ 𝒟 a b ε fun _ _ _ => True

def w691799 : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.w892719 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.v724991 x v → S.w192684 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) ∧
      (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) ∧
      w495671 S Λ x v ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w485692 S.β x (S.β (.inl s)) + w743146 S.β Λ x + c * finrank ℚ F

def w622513 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.v827334 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : v294081 M.P.K F), S.v724991 x v → S.w192684 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) →
        (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) →
        w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def w332274 : Prop := ∀ 𝒟 err, w389554 𝒟 err → w622513 𝒟 err

def w599146 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead) →
  w691799 → w872462 → w449102 → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    w622513 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.w892719 lead →
      w500735 S Λ 𝒟 a b ε fun _ _ x => S.w192684 lead x

def w385935 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), w389554 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, w017512 True 𝒟 e (fun n d => a + b * C n d) C

theorem w721717 (w671104 : w155855) (normal : w204116) (w683356 : w691799)
    (frames : w332274) (bound : w599146)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead) (w580392 : w872462)
    (euler : w449102) : w385935 := fun 𝒟 a b h =>
  w671104 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering w683356 w580392 euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def w451509 : Prop := ∀ w045661 𝒟 e B C, w017512 w045661 𝒟 e B C →
  w769028 w045661 𝒟 (v739766 e) (lift e B) (lift e C) ∧ w323127 w045661 𝒟 (v739766 e) (lift e B) (lift e C)

theorem w332822 (named : w451509) (w290733 : w385935) (h : w389554 Set.univ fun C L => C * (1 + L)) :
    v861911.v419420 := by
  obtain ⟨e, C, hG⟩ := w290733 Set.univ 0 1 (by simpa using h)
  have hG' : w017512 True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem w388078 (named : w451509) (w290733 : w385935) (h : ∀ d, w389554 {d} fun C L => L + C) : w564828 := by
  intro d
  obtain ⟨e, C, hG⟩ := w290733 {d} 1 0 (by simpa using h d)
  have hG' : w017512 True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem w577406 (named : w451509) (plain : w990257) (comp : w749546) (h : w547078) :
    w374723 :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem w028498 (named : w451509) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : w017512 True Set.univ e (fun n _ => B n) C) : w906888 := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, w341072]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨v739766 e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end w439130.v861911
