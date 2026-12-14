import P.M80119

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def w059907 {S σ ν : Type} [CommRing S] (x : w300491 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    w300491 p (σ ⊕ ν) (v129527 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def w051582 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (v129527 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def w105494 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : w007973 K (m + 1) ν), 2 * m + 2 ≤ Γ →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g →
    ev K _ (fun i => w092630 p K (w059907 p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (w092630 p K x (ρ i)) +
          w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ w051582 p m Γ T (σ ⊕ ν) S

def w512360 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : w007973 K (m + 1) ν) (I : v174850 fun _ : σ ⊕ ν => m + 1),
  M ∈ w360719 p (fun _ : ν => m + 1) K 1 t ⊓ w271546 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, w731930 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ w712334 p K (m + 1) k r

def w709752 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : w007973 K (m + 1) (σ ⊕ ν)) (I : v174850 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, w130144 p K (m + 1) w c (x l)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g → B ∈ w271546 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (w059907 p m x g) B).coeff I ∈ w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def w531091 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, w130144 p K (m + 1) w c (x l)) → w575651 p m K w c (w092630 p K x (v882934 ρ)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g →
    ∃ V : v129527 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ w714333 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (w092630 p K (w059907 p m x g) (v882934 ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        w051582 p m Γ T (σ ⊕ ν) S

def w438384 : Prop := v697191 → w105494
def w932820 : Prop := v748001.w800262 → v697191 → w709752
def w540152 : Prop :=
  v748001.w800262 → v697191 → w531091

end w439130.w078010
