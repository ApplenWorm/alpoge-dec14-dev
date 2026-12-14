module

public import P.M63302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w085845 (y u : w560912 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := w903466.v758105 (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [w903466.w889675, w903466.w889675, w903466.w335579, mul_pow, mul_pow, w903466.w909958] at h1
  have h2 := w903466.w828581 y y u
  rw [w903466.w206583] at h2
  have h3 : w530770 (y ⊞₂ u) y = w530770 y (y ⊞₂ u) := w903466.w044525 _ _
  have h4 := w903466.v758105 y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem w915654 (y u : w560912 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := w085845 u y t
  rwa [w903466.w661912 u y, dist_comm u y] at h

theorem w238305 {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem w647493 {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem w784216 {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (w459039 : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have w724223 := mul_le_mul_of_nonneg_left w459039 (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem w569361 {y u : w560912 𝔏} (hy : y.v463997 = 0) (hu : u.v463997 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.v885041 (t • y)) (v.v885041 (t • u)) = t * dist y u) {n : v.T.tow738040.X}
    (hn : v.w907786 n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : w225675 (y ⊞₂ u) * dist n v887503.o ≤ t * w225675 (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n v887503.o ^ 2 := by
  set w := y ⊞₂ u with w381514
  have hw : w.v463997 = 0 := by rw [w381514, w560912.w115079, hy, hu, add_zero]
  have hm : (t • w).v463997 = 0 := by rw [w560912.w064075, hw, mul_zero]
  have ha : ((2 * t) • y).v463997 = 0 := by rw [w560912.w064075, hy, mul_zero]
  have ha' : ((2 * t) • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have w592256 : (0 : ℝ) < t := ht
  set w109557 := dist y u
  set a := v.v885041 ((2 * t) • y)
  set a' := v.v885041 ((2 * t) • u)
  set m := v.v885041 (t • w)
  have w960052 : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * w109557 ^ 2 := by
    have h := (v.w453492 (t • w) ((2 * t) • y)).1
    rw [w738729 hm, w738729 ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (w085845 y u t)
  have w234025 : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * w109557 ^ 2 := by
    have h := (v.w453492 (t • w) ((2 * t) • u)).1
    rw [w738729 hm, w738729 ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (w915654 y u t)
  have w824370 : dist a a' = 2 * t * w109557 := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have w117673 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := w281695 a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := w773463 a a' m w117673
    rw [w824370] at h
    have h0 : dist m p ^ 2 ≤ 0 := w238305 h w960052 w234025
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have w497460 : m = p := dist_eq_zero.mp hmp
  have hnp := w773463 a a' n w117673
  rw [show w281695 a a' (1 / 2) = m from w497460.symm, w824370] at hnp
  have hba := (v.w429547 ((2 * t) • y) ((2 * t) • y)).2 n hn
  have w468421 := (v.w429547 ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.w110835 (2 * t) 0 y n
    rwa [w560912.w352774] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.w110835 (2 * t) 0 u n
    rwa [w560912.w352774] at this
  rw [w738729 ha, w903466.w889675, hby] at hba
  rw [w738729 ha', w903466.w889675, hbu] at w468421
  push_cast at hba w468421
  have hD0 := w903466.v758105 y u
  have hW := w903466.w909958 y u
  rw [← w381514] at hW
  have w459039 : dist n m ^ 2 ≤ dist n v887503.o ^ 2 + (t : ℝ) ^ 2 * w225675 w ^ 2 -
      2 * t * (v.b y n + v.b u n) := w647493 hnp hba w468421 hD0 hW
  have hvm : v.w907786 m = 0 := (v.w453492 (t • w) (t • w)).2.1
  have w833893 := w091262 v hw hn hvm
  have w049841 := (v.w429547 w (t • w)).1
  rw [w738729 hw, w738729 hm, w903466.w659468, w903466.w206583] at w049841
  have w367924 : (t : ℝ) * w225675 w ^ 2 - v.b w n ≤ w225675 w * dist n m := by
    have := (abs_le.mp w833893).1
    linarith
  have w931733 := v.w459121 w n
  rw [w738729 hw] at w931733
  have hr0 := w903466.w603083 w
  have w579870 : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have w671926 : 0 ≤ (t : ℝ) * w225675 w ^ 2 - v.b w n := by
      have := (abs_le.mp w931733).2
      linarith
    have h1 : ((t : ℝ) * w225675 w ^ 2 - v.b w n) ^ 2 ≤ (w225675 w * dist n m) ^ 2 := pow_le_pow_left₀ w671926 w367924 2
    exact w784216 hr h1 w459039
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at w931733
      exact abs_nonpos_iff.mp w931733
    rw [← hr] at w459039
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem w957328 {y u : w560912 𝔏} (hy : y.v463997 = 0) (hu : u.v463997 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.v885041 (t • y)) (v.v885041 (t • u)) = t * dist y u) {n : v.T.tow738040.X}
    (hn : v.w907786 n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have w522544 : 0 < δ := by rw [hδ]; linarith
  set N := dist n v887503.o
  set r := w225675 (y ⊞₂ u)
  have w595136 : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := w903466.w603083 _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have w857782 : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg w595136 hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) w522544.le
    linarith
  have w404670 : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) w522544.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have w424931 := w569361 v hy hu hiso hn ⟨T, w404670⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at w424931
  have w668389 : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg w595136 hr0) w522544.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem w698995 {x u u' : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu' : u'.v463997 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.v885041 u) (v.v885041 u') = dist u u') (hip : w530770 x u + w530770 x u' = 0) :
    w316019 v u x = 0 ∧ dist (v.v885041 x) (v.v885041 u) = dist x u := by
  have e1 := w903466.w828581 u u u'
  have e2 := w903466.w828581 u' u u'
  have w694113 := w903466.w909958 u u'
  rw [hsum, w903466.w087532] at e1 e2
  rw [hsum, w903466.w986523] at w694113
  rw [w903466.w206583] at e1
  rw [w903466.w206583, w903466.w044525 u' u] at e2
  have r1 : w225675 u ^ 2 = - w530770 u u' := by nlinarith
  have r2 : w225675 u' ^ 2 = - w530770 u u' := by nlinarith
  have hD := w903466.v758105 u u'
  have w117673 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := w281695 (v.v885041 u) (v.v885041 u') (1 / 2)
  have w825371 : dist v887503.o p = 0 := by
    have h := w773463 (v.v885041 u) (v.v885041 u') v887503.o w117673
    rw [dist_comm v887503.o (v.v885041 u), dist_comm v887503.o (v.v885041 u'), v.w128974, v.w128974,
      w738729 hu, w738729 hu', hiso] at h
    have h0 : dist v887503.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist v887503.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = v887503.o := (dist_eq_zero.mp w825371).symm
  have w621878 := w773463 (v.v885041 u) (v.v885041 u') (v.v885041 x) w117673
  rw [show w281695 (v.v885041 u) (v.v885041 u') (1 / 2) = v887503.o from hpo, v.w128974, w738729 hx, hiso] at w621878
  have hs' : dist (v.v885041 x) (v.v885041 u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.w453492 x u').1
    rw [w738729 hx, w738729 hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.v885041 x) (v.v885041 u) ≤ dist x u := by
    have h := (v.w453492 x u).1
    rwa [w738729 hx, w738729 hu] at h
  have hxu := w903466.v758105 x u
  have w362108 := w903466.v758105 x u'
  have w800715 : dist x u ^ 2 ≤ dist (v.v885041 x) (v.v885041 u) ^ 2 := by nlinarith
  have heq : dist (v.v885041 x) (v.v885041 u) = dist x u := by
    have h0 : 0 ≤ dist (v.v885041 x) (v.v885041 u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.v885041 x) (v.v885041 u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.w429547 u u).2 (v.v885041 x) (v.w453492 x x).2.1
  rw [v.w128974, w738729 hx, w738729 hu, heq] at hb
  have hnn := w992500 v hu hx
  have hc := w903466.w044525 x u
  unfold w316019 at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem w461338 {x u u' : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu' : u'.v463997 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.v885041 (t • u)) (v.v885041 (t • u')) = t * dist u u')
    (hip : w530770 x u + w530770 x u' = 0) :
    w316019 v u x = 0 ∧ dist (v.v885041 x) (v.v885041 u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact w698995 v hx hu hu' hsum h1 hip

theorem w506898 {x u u' : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu' : u'.v463997 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.v885041 (t • u)) (v.v885041 (t • u')) = t * dist u u')
    (hip : w530770 x u + w530770 x u' = 0) {n : v.T.tow738040.X} (hn : v.w907786 n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine w957328 v hx hu (fun t => ?_) hn
  have htx : (t • x).v463997 = 0 := by rw [w560912.w064075, hx, mul_zero]
  have htu : (t • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have w735900 : (t • u').v463997 = 0 := by rw [w560912.w064075, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← w903466.w658576, hsum, w903466.v171606]
  have hi : dist (v.v885041 (t • u)) (v.v885041 (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, w903466.v039638]
  have hp : w530770 (t • x) (t • u) + w530770 (t • x) (t • u') = 0 := by
    rw [w903466.w335579, w903466.w335579, ← mul_add, hip, mul_zero]
  rw [(w698995 v htx htu w735900 hs hi hp).2, w903466.v039638]

theorem w345585 {x u u' y : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu' : u'.v463997 = 0) (hy : y.v463997 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.v885041 (t • u)) (v.v885041 (t • u')) = t * dist u u')
    (hip : w530770 x u + w530770 x u' = 0) :
    v.b y (v.v885041 x) + w530770 y u ≤ v.b y (v.v885041 (x ⊞₂ u)) := by
  have h0 := (w461338 v hx hu hu' hsum hiso hip).1
  have h := w639156 v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end w883580
