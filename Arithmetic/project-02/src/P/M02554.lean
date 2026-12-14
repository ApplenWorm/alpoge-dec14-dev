module
public import P.M28601
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

namespace w626620

theorem w069882 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w450958.w586498 h (hq.2 k)⟩

theorem w327501 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold w522146
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem v904578 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold w522146
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem w675279 {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem w516292 (w432456 : w632013) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (w703229 : w596923 b W)
    (hD : w596923 b D) (hP : w596923 b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (w930919 (algebraMap S S' ∘ c) t ϑ W = 0 →
        w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    w564646 (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := w432456 γ ι s b W D P hW w703229 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => w450958.w586498 hB (w450958.w903527 (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def w972243 (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : w620880 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.v703907 c' t ϑ → ∑ l, aeval (𝒮.v724479 c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.v724479 c' t ϑ l * 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) l) = 0

def w737083 (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : w620880 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.v703907 c' t ϑ → ∀ y, 𝒮.v015178 c' t ϑ I ≠ 0 →
    let v := 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.v015178 c' t ϑ I' / 𝒮.v015178 c' t ϑ I) (w326534 u b I l k) * v l ^ (k : ℕ) = 0

def w558414 : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (w620880 γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), w972243 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        w737083 𝒮 n b I l S S' c u t ϑ

theorem w955713 (S : Type) [Field S] [CharZero S] (c : γ → S) (u : w620880 γ σ s r n → S) :
    (∀ j, w558414 𝒮 ρ n j S c u) ↔ v437085 𝒮 ρ c n (w377315 u) (w326534 u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm w573381 l => h (.inr (b, I, l)) S' t ϑ hreg y hm w573381⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ w573381
      exact (h S' t ϑ hreg b).2 I y hm w573381 l

end w626620

open w626620 in
theorem w459674 : w877420 := by
  intro w947525 w432456 htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, w963259, hconj⟩ := w947525
  have hW : w596923 (G g) 𝒮.W :=
    w069882 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (w327501 hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := w327501 hG (G g)
  have w347990 : ∀ j, w564646 (w558414 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact w516292 w432456 𝒮.W D P 𝒮.monic hW hD hP hB (w972243 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact w516292 w432456 𝒮.W D P 𝒮.monic hW hD hP hB (w737083 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using w675279 hs ha
  exact w963259 _ _ _ _ _ (w955713 𝒮 ρ n) (hmono _ _ _ _ _ (v904578 hG hK (G^[2] g)) (hconj _ _ _ _ _ w347990))

end w439130.v262029.w988133.v645707.w049159
