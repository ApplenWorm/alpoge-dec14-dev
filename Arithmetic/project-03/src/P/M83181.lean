module
public import P.M16638

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace v100803

variable {R S : Type*} [CommRing R] [CommRing S] (ν : v100803 R)

def w796843 (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def w889350 (p : R[X]) : ℕ := sInf {N | ν.w796843 N p}

private theorem w088672 {N M : ℕ} {p : R[X]} (h : ν.w796843 N p) (hNM : N ≤ M) :
    ν.w796843 M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem w454724 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem w270538 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.w796843 (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← w454724]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem w635008 (p : R[X]) : ∃ N, ν.w796843 N p :=
  ⟨_, w270538 ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem w939173 (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem w164836 (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem w440151 (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, w164836, List.map_cons,
      List.sum_cons, add_mul]

private theorem w441002 (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem w176238 (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem w865111 (μ : v100803 S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.w704199 x l.sum
    omega

private theorem w063930 (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem w927130 (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem w037887 {N : ℕ} {p : R[X]} : ν.w889350 p ≤ N ↔ ν.w796843 N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.w635008 p
    exact w088672 ν (Nat.sInf_mem (s := {N | ν.w796843 N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem w045545 : ν.w889350 0 = 0 := by
  exact Nat.le_zero.1 (ν.w037887.2 ⟨[], by simp, by simp, by simp⟩)

theorem w204602 : ν.w889350 1 = 0 := by
  exact Nat.le_zero.1 (ν.w037887.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem w617275 (p : R[X]) : ν.w889350 (-p) ≤ ν.w889350 p := by
  obtain ⟨l, hl, hs, e⟩ := ν.w037887.1 (le_refl (ν.w889350 p))
  refine ν.w037887.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [w939173, e]

theorem w664663 (p : R[X]) : ν.w889350 (-p) = ν.w889350 p := by
  exact le_antisymm (ν.w617275 p) (by simpa using ν.w617275 (-p))

theorem w463850 (p q : R[X]) : ν.w889350 (p * q) ≤ ν.w889350 p + ν.w889350 q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.w037887.1 (le_refl (ν.w889350 p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.w037887.1 (le_refl (ν.w889350 q))
  refine ν.w037887.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [w441002, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.w838423 s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [w440151, ← e₁, ← e₂]

theorem w937279 (p q : R[X]) : ν.w889350 (p + q) ≤ max (ν.w889350 p) (ν.w889350 q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    w088672 ν (ν.w037887.1 (le_refl (ν.w889350 p))) (le_max_left _ (ν.w889350 q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    w088672 ν (ν.w037887.1 (le_refl (ν.w889350 q))) (le_max_right (ν.w889350 p) _)
  refine ν.w037887.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def v185148 : v100803 R[X] where
  size := ν.w889350
  size_zero := ν.w045545
  size_one := ν.w204602
  w745277 := ν.w664663
  w838423 := ν.w463850
  w704199 p q := (ν.w937279 p q).trans (by omega)

abbrev w284285 : v100803 R[X][Y] := ν.v185148.v185148

theorem w343148 (p q : R[X]) : ν.v185148.size (p + q) ≤ max (ν.v185148.size p) (ν.v185148.size q) + 1 :=
  ν.w937279 p q

theorem w199580 (p : R[X]) : p.natDegree ≤ ν.v185148.size p := by
  show p.natDegree ≤ ν.w889350 p
  obtain ⟨l, -, hs, e⟩ := ν.w037887.1 (le_refl (ν.w889350 p))
  generalize ν.w889350 p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [w176238]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem w346405 (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.v185148.size p * (ν.v185148.size p + 1) := by
  show _ ≤ 2 ^ ν.w889350 p * (ν.w889350 p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.w037887.1 (le_refl (ν.w889350 p))
  generalize ν.w889350 p = N at hl hs ⊢
  subst e
  rw [w176238]
  refine (w865111 ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem w572867 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.v185148.size p ≤ a + c := by
  exact ν.w037887.2 (w270538 ν hp hc)

theorem w166524 (k : ℕ) (c : R) : ν.v185148.size (monomial k c) ≤ ν.size c + k := by
  exact ν.w037887.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem w658910 (c : R) : ν.v185148.size (C c) ≤ ν.size c := by
  have := ν.w166524 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem w470456 : ν.v185148.size (X : R[X]) ≤ 1 := by
  have := ν.w166524 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem w553404 (μ : v100803 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.v185148.size (p.map f) ≤ ν.v185148.size p := by
  show μ.w889350 _ ≤ ν.w889350 p
  obtain ⟨l, hl, hs, e⟩ := ν.w037887.1 (le_refl (ν.w889350 p))
  refine μ.w037887.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, w063930]

theorem w116568 (μ : v100803 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.w284285.size (p.map (mapRingHom f)) ≤ ν.w284285.size p := by
  exact ν.v185148.w553404 μ.v185148 (mapRingHom f) (fun r => ν.w553404 μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : w767388 G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem v951357 (hp : ν.v185148.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.w199580 p).trans hp) le_rfl

theorem w940624 (hp : ν.v185148.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.w346405 p k).trans ?_
  have h₁ : 2 ^ ν.v185148.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.v185148.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.v185148.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.v185148.size p * (ν.v185148.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.w738684 le_rfl le_rfl

theorem w810820 (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.v185148.size p ≤ G^[i + 1] b := by
  exact (ν.w572867 hp hc).trans (hG.v707039 le_rfl le_rfl)

theorem w473016 (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.w284285.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.v185148.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.w810820 hG (hu' l) fun k => hc k l
  exact (ν.v185148.w572867 (hG.up hu (Nat.le_succ i)) hc').trans (hG.v707039 le_rfl le_rfl)

theorem w795537 (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.v185148.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.w166524 n x).trans (hG.v707039 hx hn)

theorem w655083 (hx : ν.size x ≤ G^[i] b) : ν.v185148.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.w658910 x).trans hx) le_rfl

theorem w610292 : ν.v185148.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.w877084 (i + 1) b
  exact ν.w470456.trans (by omega)

theorem w264976 (hp : ν.v185148.size p ≤ G^[i] b) : ν.v185148.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.v951357 hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.w940624 hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.w174568 (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.w838423 _ _).trans (hG.v707039 h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.w810820 hG hd' hc) (by omega)

private theorem w604014 (μ : v100803 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.v185148.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.w037887.1 hp
  have w220495 : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.w838423 (f t.2) (y ^ t.1)
    have h₂ := μ.v756821 y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, w927130]
  refine (w865111 μ _ w220495).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.w089393 le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.v707039 (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.v904578 le_rfl le_rfl)
  have hB := hG.w877084 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.v904578 hL hC

theorem w214703 (hp : ν.v185148.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.w604014 hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem w702655 (hp : ν.v185148.size p ≤ G^[i] b) (hq : ν.v185148.size q ≤ G^[i] b) :
    ν.v185148.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.w604014 hG ν.v185148 C ν.w658910 hp hq

theorem w213079 (hp : ν.v185148.size p ≤ G^[i] b) : ν.w284285.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.w553404 ν.v185148 C ν.w658910 p).trans hp) le_rfl

end Level

end v100803

end w439130.w250134
