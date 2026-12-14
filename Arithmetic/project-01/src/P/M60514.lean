module

public import P.M01257

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w946338

section w760012
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem w852039 {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem w825705 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → w203314 a N f g = 2 * G ∨ w203314 a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := w097415 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := w567745 (Set.injOn_id _) hG h h' hd hfg
  rw [w852039 ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem w328103 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) : 0 ≤ w203314 a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := w686564 a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem w913718 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < w203314 a N f g) : w912014 a N f g := by
  obtain ⟨G, hG⟩ := w825705 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem w353946 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (h' : IsCoprime f' g') :
    w689577 f g = w689577 f' g' ∨ w203314 a N f' g' ≤ -w203314 a N f g := by
  obtain ⟨G, hG⟩ := w825705 ha N
  have h0 := w328103 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < w203314 a N f' g'
  · exact Or.inl (w556195 h.1 h' (w402231 ha h.1 h' (by omega) hp))
  · right
    omega

theorem w006643 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < w203314 a N f' g') : w689577 f g = w689577 f' g' := by
  have h0 := w328103 ha h
  exact (w353946 ha h h').resolve_right (by omega)

def w017850 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ w203314 a N f g = x}

theorem w746312 (h : w912014 a N f g) : w017850 a N = w203314 a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem w623273 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |w017850 a N - w017850 a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := w686564 a ha N
  obtain ⟨f', g', h', -⟩ := w686564 a' ha' N
  have h1 := abs_le.1 (w875228 a a' N f g)
  have h2 := abs_le.1 (w875228 a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [w746312 h, w746312 h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem w210428 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    w203314 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, w161648 (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold w161648
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold w203314 w057002
  omega
end w760012

section Expand
variable {k : Type} [Field k]

theorem w502696 (q : ℕ) (f g : k[X]) : w555703 (expand k q f) (expand k q g) = q * w555703 f g := by
  simp only [w555703, natDegree_expand, mul_comm _ q, mul_max]

theorem w881742 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    w465446 l (expand k q f) (expand k q g) = expand k q (w465446 l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [w465446]

theorem w403603 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem w039359 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    w698702 b (p * D) (expand _ p q) = p * w698702 b D q := by
  induction b using OnePoint.rec with
  | infty => simp [w698702, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, w403603 v q (Fact.out : p.Prime).ne_zero]

theorem w437571 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    w161648 (p * a) b l (expand _ p f) (expand _ p g) = p * w161648 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold w161648
  rw [w881742, w502696, w039359]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem w100314 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    w203314 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * w203314 a N f g := by
  simp only [w203314, w057002, w437571, w502696, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem w023570 (f g : (ZMod p)[X]) : w689577 (expand _ p f) (expand _ p g) = w689577 f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [w689577, w502696, coeff_expand_mul' hp]
  | coe v => simp [w689577, expand_eval, ZMod.pow_card]

theorem w160949 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : w590808 n N b l D x y) :
    w590808 (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v w573381 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [w881742, w039359]
    rcases h v w573381 with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem w962392 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    w630136 (fun v => p * n v) N b = expand _ p (w630136 n N b) := by
  rw [ZMod.expand_card, w630136, w630136, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem w736465 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : w912014 a N f g) : w912014 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (w328103 ha h).lt_or_eq with h0 | h0
  · refine w913718 (fun v => (ha v).mul_left p) hfg ?_
    rw [w100314]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [w100314, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := w097415 (fun v => a v / 2) N id id (Set.injOn_id _)
  have w736210 : G = 0 := by
    have key := w567745 (Set.injOn_id _) hG hs hs' hd h.1
    rw [w852039 ha] at key
    unfold w203314 at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst w736210
  have he := w160949 hs
  have w681963 := w160949 hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he w681963
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      w630136 (fun v => p * (a v / 2)) N id := by
    rw [w962392, ← hd, map_sub, map_mul, map_mul]
  have key := w567745 (G := 0) (Set.injOn_id _) (Nat.zero_le _) he w681963 hd' h'
  have w158765 : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [w158765] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end w357961.w080701.w946338
