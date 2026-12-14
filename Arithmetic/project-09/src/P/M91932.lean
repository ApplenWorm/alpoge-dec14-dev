import P.M68327
import P.M55100
import P.M65644
import P.M19130

noncomputable section
namespace w439130.v861911.w071360
open w313156 NumberField Height MvPolynomial Module V V.v878938

def w907077 : Prop :=
  ∀ (S T : System) (w105730 : S.σ ≃ T.σ) (w475920 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr w105730 w475920 l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (w475920 i) = rename (Equiv.sumCongr w105730 w475920) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → w500735 T (Equiv.sumCongr w105730 w475920 '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        w500735 S Λ 𝒟 a b ε fun _ _ _ => True

def w906110 : Prop := w907077 → w155855

def w590568 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    w495671 S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        w495671 S Λ x v ∧
      w743146 S.β Λ (fun l => c (S.β l) * x l) = w743146 S.β Λ x

def w179493 : Prop := w590568 → w204116

open Classical in
def v668546 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def w662514 : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (w094451.v015178 S v I) ≤
        κ * abv (x (I t)) * abv (w094451.v015178 S v (Function.update I t b))

def w181489 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.v724991 x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (w094451.v015178 S v J) * ∏ t, v668546 S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (w094451.v015178 S v I) * ∏ t, v668546 S Λ abv x b (J t)

def w014273 : Prop := w662514 → w181489

open Classical in
def w606860 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.w892719 lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (w283160 : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (w283160 (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (w283160 (S.β (.inl t))))) ∧
        (∀ t, x (w283160 (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (w283160 (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.v810589 lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.w794167 lead x (w283160, I, c) t ≠ 0) → S.w105166 lead x v (w283160, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (w544777 Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (w283160 (S.β (.inl s))))) *
                (∏ t : S.v810589 lead, if I t.1 ∈ Λ then 1 else abv (S.w794167 lead x (w283160, I, c) t)) *
                  abv (S.w105166 lead x v (w283160, I, c)))

def w875900 : Prop := w181489 → w606860

def w861932 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.w892719 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (w544777 Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v k))

def w676294 : Prop := w606860 → w861932

def w828550 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.w892719 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) ∧
      ((∃ t, w (S.w794167 lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (w544777 Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v k)

def w707387 : Prop := w606860 → w828550

def w169627 : Prop := w861932 → w828550 → w691799

end w439130.v861911.w071360
