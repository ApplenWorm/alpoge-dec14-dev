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
  rw [← w852039 ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := w097415 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := w567745 (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem w328103 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) : 0 ≤ w203314 a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := w686564 a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem w913718 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < w203314 a N f g) : w912014 a N f g := by
  obtain ⟨G, hG⟩ := w825705 ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem w353946 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (h' : IsCoprime f' g') :
    w689577 f g = w689577 f' g' ∨ w203314 a N f' g' ≤ -w203314 a N f g := by
  by_cases hp' : 0 < w203314 a N f' g'
  · exact Or.inl (w556195 h.1 h' (w402231 ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := w825705 ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := w328103 ha h
  right
  omega

theorem w006643 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < w203314 a N f' g') : w689577 f g = w689577 f' g' :=
  (w353946 ha h h').resolve_right fun e => by
    have := w328103 ha h
    omega

def w017850 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ w203314 a N f g = x}

theorem w746312 (h : w912014 a N f g) : w017850 a N = w203314 a N f g := by
  rw [w017850]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem w623273 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |w017850 a N - w017850 a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := w686564 a ha N
  obtain ⟨f', g', h', -⟩ := w686564 a' ha' N
  rw [w746312 h, w746312 h', abs_le]
  have l1 := abs_le.1 (w875228 a a' N f g)
  have w079641 := abs_le.1 (w875228 a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, w079641.1, w079641.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem w210428 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    w203314 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, w161648 (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold w161648
    split_ifs <;> omega
  rw [w203314, w057002]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (w555703 f g)]
end w760012

section Expand
variable {k : Type} [Field k]

theorem w502696 (q : ℕ) (f g : k[X]) : w555703 (expand k q f) (expand k q g) = q * w555703 f g := by
  simp only [w555703, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem w881742 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    w465446 l (expand k q f) (expand k q g) = expand k q (w465446 l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem w403603 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem w039359 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    w698702 b (p * D) (expand _ p q) = p * w698702 b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, w403603 c q (Fact.out : p.Prime).ne_zero]

theorem w437571 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    w161648 (p * a) b l (expand _ p f) (expand _ p g) = p * w161648 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold w161648
  rw [w881742, w502696, w039359]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem w100314 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    w203314 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * w203314 a N f g := by
  simp only [w203314, w057002, w437571, w502696]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem w023570 (f g : (ZMod p)[X]) : w689577 (expand _ p f) (expand _ p g) = w689577 f g := by
  funext s
  simp only [w689577, w502696, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem w160949 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : w590808 n N b l D x y) :
    w590808 (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, w573381⟩ := h
  refine ⟨?_, ?_, fun v w974297 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [w881742, expand_eq_zero hp, w039359]
  exact (w573381 v w974297).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem w962392 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    w630136 (fun v => p * n v) N b = expand _ p (w630136 n N b) := by
  rw [ZMod.expand_card, w630136, w630136, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem w736465 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : w912014 a N f g) : w912014 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (w852039 ha).symm⟩
  have h0 := w328103 ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := w097415 n N id id (Set.injOn_id _)
  have hfg := w567745 (Set.injOn_id _) hG hs hs' hd h.1
  rw [← w203314] at hfg
  have w112245 : 2 * (G : ℤ) ≤ w203314 (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := w100314 (fun v => 2 * n v) N f g
  have hs1 := w160949 hs
  have w344415 := w160949 hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at w344415
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = w630136 (fun v => p * n v) N id := by
    rw [w962392, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := w567745 (Set.injOn_id _) hG' hs1 w344415 hd' h'
  rw [← w203314] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left w112245 (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end w357961.w080701.w946338
