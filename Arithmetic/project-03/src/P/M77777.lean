module

public import P.M28601

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial
open Fintype (card)

namespace v154789

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def v495401 (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem w815599 (m : ν → Fin (n + 1)) (i : ν) : v495401 m i = m i := rfl

theorem w727040 : Function.Injective (v495401 (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [w815599] using DFunLike.congr_fun h i)

theorem w696045 (m : ν → Fin (n + 1)) : ((v495401 m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem w898660 (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ v495401 m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : w620880 γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem w663030 : w326534 u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (v495401 m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem w200724 (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (w326534 u b I l k).coeff (v495401 m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [w663030, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ w713276
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (w713276 (w727040 h)).elim
  · intro hm'
    simp [hm] at hm'

theorem w598154 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → v495401 m ≠ α) :
    (w326534 u b I l k).coeff α = 0 := by
  rw [w663030, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem w575880 : (w326534 u b I l k).totalDegree ≤ n := by
  rw [w663030]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((w696045 m).le.trans (Finset.mem_filter.1 hm).2)

theorem w607967 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (w326534 u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ v495401 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [w200724 u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [w598154 u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def v299010 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (w741417 : S) : w620880 γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (v495401 m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => w741417

theorem w665848 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (w741417 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    w326534 (v299010 (γ := γ) z q t₀ w741417) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ v495401 m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [w200724 _ b I l k m hm]
    rfl
  · push Not at h
    rw [w598154 _ b I l k α h]
    by_contra w713276
    obtain ⟨m, hm, he⟩ := w898660 α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm w713276))).trans (hq b I l k))
    exact h m hm he

end Encode

end v154789

theorem w226504 : w574387 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨v154789.w575880 u b I l k, v154789.w607967 u b I l k⟩,
    fun z q t₀ w741417 hq => ⟨v154789.v299010 z q t₀ w741417, rfl, v154789.w665848 z q t₀ w741417 hq, rfl, rfl⟩⟩

end w439130.v262029.w988133.v645707.w049159
