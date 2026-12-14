import P.M76228
import P.M91580
import P.M21750

set_option autoImplicit false
noncomputable section
namespace w399838.F
open w581521 w581521.w063846 Matrix
open w810138 (w890648 w536605)
open w810138.F (w357546)
open w299695 (w981314 w587236)

section
variable (D : w063846) (M : ℕ) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ)
def w862013 (y : w295602 D.n ℝ) : Set (w295602 D.n ℝ) := w059429 (D.w499190 M) (D.v460018 (D.v804134 y) y)
def w707236 (S : Set (w295602 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.w668408 U y ∧ D.v699124 U N ∧ S = w059429 (D.w499190 M) (D.v460018 U y)
abbrev w979849 := w733592 D.L D.y₀ (D.w499190 M)
def w889363 (PP : Finset (w473129 D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.w499190 M, ∃ P ∈ PP, D.v035323 P c (v089970 γ y)
def w509102 (P : w473129 D.n) (c C : ℝ) : Prop := ∀ U y N, D.v035323 P c y → D.w496948 U y → D.v699124 U N →
  ∃ v : w427199 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, w684624 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • w684624 a - w684624 (v *ᵥ a)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0
def w260641 (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, w810138.F.w047238 ⊥ d (θ p) → ∃ N ≤ b * d ^ b, w707236 D M (w862013 D M p) N
def w230701 (𝔉 : w295602 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → w981314 D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (w295602 D.n ℝ)) (v : w295602 D.n ℝ → w427199 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
      D.w676963 y ∧ w810138.w750543 (w536605 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)
def w704127 (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ w889363 D M PP c ∧
  ∀ P ∈ PP, w509102 D P c b ∧ w230701 D θ (D.v035323 P c) C
def w617510 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.w499190 M ≤ Γ → Γ ≤ D.w499190 1 → ∀ V, v556251 D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), v715206 d K ∧ ζ ∈ K ∧ w981314 D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → v715206 d K → ζ ∈ K → w981314 D.X θ K δ V →
    {W | w061664 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | w061664 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, w061664 D.L D.y₀ Γ V W → (∃ Z, w981314 D.X θ K ω Z ∧ v005280 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | w733592 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ w571007 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def w534253 {r : ℕ} (θ' : Fin r → w196953 D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (w651722 D.L D.y₀ θ' K δ V → w981314 D.X θ K (a * δ) V) ∧ (w981314 D.X θ K δ V → w651722 D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def w460991 : Prop := w911354 fun D M _ _ θ => (∀ S, w979849 D M S ↔ ∃ U y, D.w668408 U y ∧ S = w059429 (D.w499190 M) (D.v460018 U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | w979849 D M S ∧ p ∈ S} (w862013 D M p) ∧ w810138.F.dim D.X (w357546 θ) (w862013 D M p) = D.sd p ∧
    ∀ N, w707236 D M (w862013 D M p) N ↔ ∃ U, D.w668408 U p ∧ D.w457948 U p = D.sd p ∧ D.v699124 U N
def w222011 : Prop := w911354 fun D M _ _ θ => ∀ V U N v (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
  w810138.F.v556251 D.X (w357546 θ) V → D.w676963 y → w810138.w750543 (w536605 w) → w890648 1 (w536605 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.v547096 U N v → D.w668408 U (y 0) → D.w457948 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)) → w810138.F.v383889 D.X θ (w862013 D M) V (y 0)
def w958894 : Prop := ∀ (D : w063846) M, 0 < M → ∃ c PP, 0 < c ∧ w889363 D M PP c
def w007567 : Prop := ∀ (S : w911996) (D : w063846) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  w810138.F.Spec D.X ((S.C D).θ M) (w979849 D M) (w862013 D M) (w707236 D M) ζ
def w894720 : Prop := ∀ S, w650551 S → ∀ (D : w063846) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, w260641 D M ((S.C D).θ M) b
def w279450 : Prop := w911354 fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, w230701 D θ (D.v035323 P c) C
def w559914 : Prop := w911354 fun D M _ _ θ => ∀ b C δ n, w704127 D M θ b C → 0 < n →
  w587236 D.X θ (w862013 D M) (w707236 D M) δ n (b * C δ (2 * n) * b)
def w662694 : Prop := w911354 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → w810138.F.Spec D.X θ (w979849 D M) (w862013 D M) (w707236 D M) ζ →
  w704127 D M θ b C → w260641 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    w617510 D M θ ζ (fun δ e => (w731930 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def w937554 : Prop := w911354 fun D M _ _ θ => w810138.F.w174506 θ w810138.F.w340002 D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ v827334 D.L D.y₀ θ' M R ζ' ∧ w534253 D θ θ' ζ' a

end w399838.F
