module
public import P.M77105
public import P.M24525
public import P.M80595

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S]

def v100803.v105761 (ν : v100803 R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem w540307 (ν : v100803 R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.v185148.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.w572867 ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace v100803.v105761

variable {ν : v100803 R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.v105761 ρ Z) (hW : W ⊆ Z) : ν.v105761 ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

theorem v688826 (h : ν.v105761 ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.v207317 (i := i + 4))⟩

theorem w913582 {q : S[X]} (h : ν.v105761 ρ (w270035 q)) (hq : (w900740 S).v185148.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.v185148.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := w540307 ν ρ fun k => h _ (Set.mem_range_self k)
  rw [w153303] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.v749740 hq) (by omega))⟩

theorem w126647 {q : S[X][Y]} (h : ν.v105761 ρ (w344380 q)) (hq : (w900740 S).w284285.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.w284285.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.v185148.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := w540307 ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (w900740 S).v185148.w940624 hG hq j
    rw [w153303] at h₁
    exact hG.v749740 h₁
  obtain ⟨q₀, e, hs⟩ := w540307 ν.v185148 (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (w900740 S).v185148.v951357 hG hq
  exact hG.up (hG.v707039 (hG.up h₂ (by omega)) le_rfl) (by omega)

end v100803.v105761

variable {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141}
include hG

theorem w201712.w841495.w115046 {t : w201712 s S} (ht : t.w841495 (w900740 S) (G^[i] b))
    (hs : s.w841495 (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* S), ν.v105761 ρ Z →
        ∃ t₀ : w201712 s R, t₀.w560990 ρ = t ∧ t₀.w841495 ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : v413650 s.σ.g, Fin (w406514 s.σ.g k.1) × v126896 (k.1 * s.σ.w095456 ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.w622650, t.q, t.w389306} ∪
      ⋃ η, w344380 (t.w810337 η) ∪ w270035 (t.denom η) ∪ w270035 (t.w647359 η), ?_, ?_⟩
  · have hA := hG.w789448 (hs.model.w994512 hG) t.core
    have hB := hG.w789448 (hG.up (hs.branch.w935283 hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.w236986
    have hp := hs.model.w292778 hG
    have hL : Nat.card (Σ k : v413650 s.σ.g, Fin (w406514 s.σ.g k.1) × v126896 (k.1 * s.σ.w095456 ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.w968438 (hG.up (w439537 hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := w112956 hG hg k
      have hd : k.1 * s.σ.w095456 ^ 2 ≤ G^[i + 6] b :=
        hG.v904578 (hG.up hk (by omega))
          (hG.v049081 (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.v764192 (by norm_num)))
      exact hG.w375862 (hG.w623132 (hG.up (w953198 hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.w162816 hd) (by omega))
    have hC := hG.w789448 hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.w622650, t.q, t.w389306} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.v015612 _ (hG.v015612 _ (hG.v015612 _ (hG.w633539 (i := i) _)))
    have hE : (⋃ η, w344380 (t.w810337 η) ∪ w270035 (t.denom η) ∪ w270035 (t.w647359 η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.w557650 (hG.up (hs.w895229 hG) (by omega)) fun η => ?_
      refine hG.v685523 (hG.v685523 ((w900740 S).w064766 hG (ht.w810337 η))
        (hG.w535839 ((w900740 S).w994108 hG (ht.denom η)) (by omega))) ?_
      exact hG.w535839 ((w900740 S).w994108 hG (ht.w647359 η)) (by omega)
    have h₁ := hG.v685523 hA hB
    have h₂ := hG.v685523 h₁ (hG.w535839 hC (by omega))
    have h₃ := hG.v685523 h₂ (hG.w535839 hD (by omega))
    exact hG.w535839 (hG.v685523 h₃ (hG.w535839 hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core w359813 w694263 using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch w061005 w394148 using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft w645879 using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, w094317⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨w622650, hUinv, w395330⟩ := hρ t.w622650 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨w389306, w781514, w051488⟩ := hρ t.w389306 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof w105965 w473490 using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).w126647 hG (ht.w810337 η)
  choose den w785428 hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).w913582 hG (ht.denom η)
  choose w644784 w227041 hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).w913582 hG (ht.w647359 η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.v207317 (i := i + 4)
  refine ⟨⟨core, branch, left, U, w622650, q, w389306, cof, den, w644784, t.w144115⟩, ?_, ?_⟩
  · simp only [w201712.w560990, w694263, w394148, w645879, w094317, w395330, eq, w051488, w105965, w785428, w227041]
  · exact ⟨fun l => (w359813 l).trans h₁, fun l => (w061005 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, w781514.trans h₁, w473490, hden, hwit,
      fun η => hG.up (ht.w144115 η) (by omega)⟩

end w439130.w250134
