import P.M58304
import P.M21750
import P.M41451
import P.M21856

set_option autoImplicit false
noncomputable section
namespace w056784
open w810138 w228282 Matrix Complex MvPolynomial
open w299695 (w524132 E w731930)
open w228282.w642562 (w870640 ht w909225 w654877 w337852 w022064 w703009 w536022 w740649 v261831 w775760 w903345 w886607 w317680)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def v080436 (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure w209881 (g M b : ℕ) : Prop where
  pure : w299695.w534818 g M b ∧ w299695.w587303 g M b
  good : w228282.w767388 g M (1 / N.v040221 g) (w102747 g M)
  low : ∀ τ : w300491 g, v354052 (1 / N.v040221 g) τ → ∀ y, Real.exp (-(b * (1 + w893002 τ))) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ b
  rel : ∀ (f : Option (w468798.w612121 g) → w529675 g M) (c : Fin (g + 2) → w529675 g M), ∃ P : MvPolynomial (Option (w468798.w612121 g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ w250134.w418758 P b (2 ^ b) ∧ ∀ τ ∈ w499241 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * w814753 M τ (f i)) fun j => s' * w317680 M τ (c j) z) P = 0
def w638137 : Prop := ∀ g M, v080436 6 g M → w209881 g M (E 95 M)
def w863139 (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def w323743 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) (R : ℕ) : Prop :=
  w863139 g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ w591806 𝔲 R
def w656811 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), v974137 g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, v080436 k g M → ∀ r 𝔲 D R, w323743 D R → P g r M 𝔲 D R

def w574571 {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : w870640) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def w294455 {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, w250134.w418758 F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def v996760 {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def w992178 {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ w299695.w042895 Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def w688599 {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, w250134.w418758 f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def w697402 : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), w524132 R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', w688599 (E 2 R) a q' → ∃ q, w688599 R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def w007594 : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), w524132 R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), w574571 a d H →
  (∀ q, w688599 R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    w574571 (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def w344132 : Prop := ∀ g M, v080436 6 g M → ∀ r R, w863139 g r M R → ∀ c₀ : w247873 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (w247873 g r M)) ℤ),
  (∀ f ∈ 𝓔, w250134.w418758 f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ w982834 g r, w228282.co M T c₀ ≠ 0 →
    aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) (F.v343061 (w228282.co M) c₀ T)) f = 0) ∧
  ∀ x : w247873 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) x) f = 0) → w932892 (w102747 g M) x →
    ∃ T ∈ w982834 g r, w228282.co M T c₀ ≠ 0 ∧ F.v343061 (w228282.co M) c₀ T = x

def w334230 (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ N.w794850 (v918804 T) ∧ (∀ i j, |w340883 T i j| ≤ 1) ∧ ∀ i j, |(w833695 T i j).re| ≤ 1
def w623087 (b : ℕ) (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ ∃ T₀, w334230 T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def w804152 : Prop := ∀ g M, v080436 6 g M → ∀ r R, w863139 g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (w300491 (g + r))) (v : w300491 (g + r) → ι → ℤ) (f : β → MvPolynomial (w247873 g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ v297605 (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, w299695.w042895 Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, w623087 R p ∧ (∀ k, eval (w228282.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (v676901 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  w731930 (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → w300491 (g + r)) (d : ℂ → ι → ℂ), w481202 T ∧ w750543 d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ w890648 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (w228282.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (v676901 (T t))) (Q l) = 0

def w033789 : Prop := w656811 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  w299695.w981314 (w982834 g r) D.θ Set.univ R V → ∀ s ∈ w982834 g₁ r₁, ∀ (k N : ℕ) (S : Finset (w300491 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (w982834 g r) D.w357546 (D.v657442 p) = k ∧ ∃ 𝔥, w228282.w668408 𝔥 (w228578 s p) ∧ w117227 𝔥 N ∧
      ∀ T ∈ w982834 g r, w228282.w668408 𝔥 (w228578 s T) → T ∈ D.v657442 p) →
    (∀ p ∈ S, ∀ q ∈ S, w478944 (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.v383889 V p
def w134636 : Prop := w656811 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), w294455 R 𝒢 →
  ∀ (k k₁ : w870640) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ v996760 (w982834 g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), w642562.w882505 M ∈ k → (∀ i, w022064 (D.θ T) i ∈ k) → w703009 M T k₁ y → w536022 M 𝔲 T →
      w740649 𝔲 (v996760 (w982834 g r) D.θ 𝒢 fun i => (a i : ℂ)) T → w654877 k (v261831 M 𝔲 T) t →
      ht y ≤ E 30 R * (w909225 k + t + Module.finrank ℚ k + ht a)
def w269973 : Prop := ∀ g M, v080436 8 g M → ∀ r R, w863139 g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w886607 𝔲 → w703009 M T k y → w703009 M T' k y' →
    (w654877 k (w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T'))) (ht y / A + A ^ c) ∨ w775760 𝔲 (A ^ c) T T') ∧
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧
      (T' ∉ w059429 (w457624 g r M) (w228282.v460018 (v482476 g 𝔲) T) ∨ v261831 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ w903345 𝔲 (E 170 R') T')
def w110939 : Prop := ∀ g M, v080436 7 g M → ∀ r R, w863139 g r M R → ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), w228282.w668408 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ w228282.v804134 T) ∧ w117227 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def w517395 : Prop := w656811 7 fun g r _ _ D R => ∀ p ∈ w982834 g r, ∀ d (t : ℝ), w574571 (w022064 (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.w632472 (D.v657442 p) N
def w721227 : Prop := w656811 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), w294455 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ v996760 (w982834 g r) D.θ 𝒢 a, w574571 a d H → w574571 (Sum.elim a (w022064 (D.θ p))) d t →
    ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) p → w574571 (Sum.elim a (w022064 (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : w300491 (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (w882505 M) = w882505 M ∧
        F.v089376 (w982834 g r) D.θ σ p p' ∧ w228282.w496948 𝔫 p' ∧ v482476 g 𝔲 ≤ 𝔫 ∧ w228282.v460018 𝔫 p' ⊆ w228282.v460018 (w240665 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < w228282.w457948 𝔫 p' ∧ w117227 𝔫 (E 350 R)
def w962428 : Prop := w033789 → w134636 → w269973 → w721227
def w157560 : Prop := ∀ g M, v080436 6 g M → ∀ r R, w863139 g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, w228282.w496948 𝔫 T → v482476 g 𝔲 ≤ 𝔫 → w117227 𝔫 R →
  ∃ (𝔮 𝔟 w271382 : Lie (g + r)) (w200115 : Sub r) (D₁ : v974137 g r M w200115) (γ : w467740 (g + r)), w228282.w668408 𝔮 T ∧ v482476 g 𝔲 ≤ 𝔟 ∧
    w228282.v460018 𝔟 T = w228282.v460018 𝔫 T ∧ v811615 𝔮 𝔟 w271382 w200115 ∧ w323743 D₁ (E 20 R) ∧ w419489 γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, w271382} : Set (Lie (g + r))), ∃ w431854, w773707 (v886128 γ.1) 𝔩 w431854 ∧ w591806 w431854.toSubmodule (E 20 R)

def w933264 : Prop := w656811 7 fun g r _ _ D R => ∀ N, {S | D.w060384 S ∧ D.w632472 S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.w060384 S → D.w632472 S N → w992178 D.θ (F.dim (w982834 g r) D.w357546 S) ((N + 2) ^ E 30 R) S
def w686870 : Prop := ∀ g M, v080436 8 g M → ∀ r R, w863139 g r M R → ∀ (𝔥 : Lie (g + r)) T, w228282.w668408 𝔥 T → w117227 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ w247873 g r M) ℤ)), w294455 (E 180 R) 𝒢 ∧
    w574571 ρ (E 180 R) (E 180 R) ∧ w059429 (w457624 g r M) (w228282.v460018 𝔥 T) = v996760 (w982834 g r) (w228282.co M) 𝒢 ρ
def w382575 : Prop := ∀ g M, v080436 9 g M → ∀ r R, w863139 g r M R → ∀ (𝔮 𝔟 w271382 : Lie (g + r)) w200115 (γ : w467740 (g + r)) a,
  v811615 𝔮 𝔟 w271382 w200115 → w228282.w668408 𝔮 a → w419489 γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, w271382} : Set (Lie (g + r))), ∃ w431854, w773707 (v886128 γ.1) 𝔩 w431854 ∧ w591806 w431854.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ w247873 g r M × w247873 g r M) ℤ)), w294455 (E 190 R) 𝒢 ∧
    w574571 ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : w247873 g r M × w247873 g r M => w228282.co M p k.1 * w228282.co M p' k.2) F = 0) ↔ ∃ δ ∈ w457624 g r M, ∃ δ' ∈ w457624 g r M,
        w228282.w668408 𝔮 (v089970 δ.1 p) ∧ w228282.w668408 w271382 (v089970 δ'.1 p') ∧ v089970 δ'.1 p' ∈ w228282.v460018 𝔟 (v089970 δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (w060384 : Set A → Prop) (sp : A → Set A) (w632472 : Set A → ℕ → Prop)
def w185028 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), w294455 R 𝒢 → ∀ a d (H : ℝ), w574571 a d H →
  ∀ p ∈ v996760 X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (w022064 (θ p) i)) → ¬ F.v383889 X θ sp (v996760 X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ w632472 (sp p) N
def w059079 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), w294455 R 𝒢 → ∀ a d (H : ℝ), w574571 a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.w061664 X (F.w357546 θ) w060384 (v996760 X θ 𝒢 a) W}.Finite ∧
    {W | F.w061664 X (F.w357546 θ) w060384 (v996760 X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.w061664 X (F.w357546 θ) w060384 (v996760 X θ 𝒢 a) W →
      w992178 θ (F.dim X (F.w357546 θ) W) ω W ∧ ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S ∧ w632472 S ω
end
def w848255 : Prop := w656811 9 fun g r _ _ D R => w185028 (w982834 g r) D.θ D.v657442 D.w632472 R (E (600 * ((g + r) ^ 2 + 2)) R)
def w385805 : Prop := w697402 → w007594 → w344132 → w033789 → w517395 → w721227 → w157560 → w382575 → w848255
def w866334 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ (R c : ℕ), F.v827334 X θ 𝒯 →
  F.Spec X θ w060384 sp w632472 ζ → w524132 R → Fintype.card κ ≤ R → R ≤ c → w632472 X c → (∀ S, w060384 S → ∃ N, w632472 S N) →
  (∀ S N N', N ≤ N' → w632472 S N → w632472 S N') → (∀ N, {S | w060384 S ∧ w632472 S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, w060384 S → w632472 S N → w992178 θ (F.dim X (F.w357546 θ) S) ((N + 2) ^ c) S) →
  w185028 X θ sp w632472 (E 1 R) c → w059079 X θ w060384 w632472 R (E 3 c)
def w133879 : Prop := w656811 9 fun g r _ _ D R => w059079 (w982834 g r) D.θ D.w060384 D.w632472 R (E (600 * ((g + r) ^ 2 + 3)) R)

end w056784
