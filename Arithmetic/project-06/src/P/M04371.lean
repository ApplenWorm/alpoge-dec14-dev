module
public import P.M10469

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc.w453006
open Polynomial w357961.w560388.w846893 w439130.V.v748001

section w223354
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem v027533 (w862524 : w800262) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ w714333 p K n x d) (e : ℕ) :
    s ^ e ∈ w714333 p K n x (e * d) := by
  induction e with
  | zero => simpa using (w862524 p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (w862524 p K n η S x).2.2.1 _ _ _ _ ih h

theorem v459462 (w862524 : w800262) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ w714333 p K n x (d v)) : ∏ v ∈ s, f v ∈ w714333 p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w862524 p K n η S x).2.1
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact (w862524 p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem v824598 (w862524 : w800262) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ w714333 p K n x d)
    (hd : d ≤ d') : s ∈ w714333 p K n x d' := (w862524 p K n η S x).1 hd h

theorem w796526 (w862524 : w800262) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : w130144 p K n x c a) (hc : c ≤ c') : w130144 p K n x c' a := fun j hj =>
  v824598 w862524 (h j hj) (by gcongr)

theorem w390933 (w862524 : w800262) (x : η → WittVector p S) (c : ℕ) : w130144 p K n x c 0 :=
  w796526 w862524 (by simpa using (w862524 p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem w475776 (w862524 : w800262) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, w130144 p K n x c (f v)) : w130144 p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w390933 w862524 x c
  | insert v s w573381 ih =>
    rw [Finset.sum_insert w573381]
    exact ((w862524 p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem w718207 (w862524 : w800262) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : w130144 p K n x c a) (e : ℕ) : w130144 p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (w862524 p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (w862524 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem w600776 (w862524 : w800262) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, w130144 p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : w130144 p K n x c₁ θ) : w130144 p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine w475776 w862524 x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact w796526 w862524 ((w862524 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (w718207 w862524 x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem w766820 {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : w130144 p K n x c a) : w130144 p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end w223354


section w748177
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem w886437 (F : w300491 p ι S) (m : v174850 dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem w975539 (ω : ι → ℝ) (m : v174850 dep) :
    v957260 p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end w748177

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem w963804 (w862524 : w800262) (w353937 : w823928) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (w573381 : w130144 p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, w130144 p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (w512847 : ∀ i, w130144 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : v129527 K fun _ : η ⊕ ζ => n) (k w568087 : ℕ) (hk : R ∈ w271546 p _ K 1 k) (hκ : R ∈ w271546 p _ K (Sum.elim 0 1) w568087) :
    v ^ (c * w568087 * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ w714333 p K n x (k + 2 * (c * w568087) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [w886437, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      w714333 p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * w269440 p w) := by
    refine v459462 w862524 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact v027533 w862524 (by simpa [w269440] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      w714333 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * w269440 p w)) := by
    refine v459462 w862524 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact v027533 w862524 (by simpa [w269440, mul_div_assoc] using w512847 i l hl) _
  have hsum := w606670.1 hk m hm
  have w849875 := w606670.1 hκ m hm
  rw [w975539, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [w975539, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at w849875
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * w269440 p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * w269440 p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * w269440 p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at w849875
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * w269440 p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (w267481 w).le
  have hR' := w353937 p K n ι S x v u 1 (c * w568087) hn hvu (by simpa using w573381) _ (v824598 w862524 hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (w862524 p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine v824598 w862524 (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def v220501 (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem w870435 (hn : 0 < n) {ι : Type} (w : v973332 fun _ : ι => n) : w269440 p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [w269440, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem w662753 (w862524 : w800262) (w703352 : w124581) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ w714333 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (w592256 : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ w714333 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : v129527 K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ w271546 p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (v220501 r t) Q a ∈ w714333 p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have w886568 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let w439279 : ℕ → Submodule K Ω := fun d => w714333 p K n r (d / (p : ℝ) ^ (n - 1))
  have w536209 : Monotone w439279 := fun a b h => (w862524 p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ w439279 0 := by simpa [w439279] using (w862524 p K n η' Ω r).2.1
  have w970995 : ∀ a b, w439279 a * w439279 b ≤ w439279 (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [w439279, add_div] using (w862524 p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have w795580 := w606670.1 hQ m hm
  simp_rw [w886437, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((v220501 r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [v220501, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set w041028 := m.support.filter fun w => w.1.1.isLeft
  set w980156 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (v973332 fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ w980156 with g w = j, m w
  let w091031 : ℕ := ∑ w ∈ w041028, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ w041028, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ w980156, m w := Finset.sum_fiberwise w980156 g _
  have w237745 : ((w091031 + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) w795580
    rw [w975539, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [w091031, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, w870435 hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, w870435 hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have w844260 : w091031 + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ w886568).1 w237745
    rw [hN]; exact_mod_cast (by linarith : ((w091031 + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ w439279 w091031 := by
    have := v459462 (K := K) (n := n) w862524 (x := r) w041028
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * w269440 p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (w862524 p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact v027533 w862524 h _
      · cases (Finset.mem_filter.1 hw).2
    refine v824598 w862524 this (le_of_eq ?_)
    simp only [w091031, w870435 hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := w703352 K Ω w439279 J A (fun j a => e a * t j a) w536209 hB1 w970995
    (fun j k => by simpa [w439279] using hchar j k) (fun μ hμ => by simpa [w439279] using w592256 μ hμ) B w091031 μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (v220501 r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ w041028, ((v220501 r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [v220501, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ w980156, ((v220501 r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise w980156 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, w503105⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := w503105
        simp [v220501]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine v824598 w862524 key ?_
  rw [div_le_iff₀ w886568]
  have h1 : ((w091031 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) w844260
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section w152134
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def v588356 (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem w033612 (w : A → WittVector p Ω) (a : A) : proj a (v588356 w) = w a := by
  ext j; simp [proj, v588356, WittVector.map_coeff]

theorem w688306 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem w212604 (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem v479433 (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem w911683 {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [v479433, v479433, h]

theorem w269025 (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, w688306, Polynomial.map_id]

theorem w606511 {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : w300491 p ι (A → Ω)) (Q : v129527 K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, v479433]
  exact DFunLike.congr_fun this Q

end w152134

theorem w332148 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem w171950 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : w130144 p K n x 1 w) :
    w.coeff 0 ∈ w714333 p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem w185539 {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem w424178 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem w029608 {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end w439130.w966260.Loc.w453006

namespace w439130.w966260.Loc
open Polynomial w357961.w560388.w846893 w439130.V.v748001 w439130.w966260.Loc.w453006

theorem w917407 : w453006 := by
  intro w862524 w806785 w353937 w191590 w703352 δ n
  obtain ⟨c₁, hc₁⟩ := w806785 δ 2 n
  obtain ⟨c₂, hc₂⟩ := w806785 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ w568087 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE w034648 hvp w694793 w937202 w565847 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set w119870 := T.vp.coeff 0 with w774270
  set k₂ := w475049 (c₂ + 1) w568087 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.w705934 a] (Sum.elim (T.y · a) fun v => ![T.w456816 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := v220501 r t
  let u : A → Ω := fun _ => w119870⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, w130144 p K n x 1 (x l) := (w862524 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, w130144 p K n x' 1 (x' o) := (w862524 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, w130144 p K n x' c a → w130144 p K n x' c' b →
      w130144 p K n x' (c + c' : ℕ) (a * b) := (w862524 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, w130144 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have w239111 : ∀ j, w130144 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : w130144 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, w130144 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * w119870⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (w239111 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => v588356 fun a => T.w456816 i (T.s i a)
  have w575709 : ∀ i a, proj a (Θ i) = T.w456816 i (T.s i a) := fun i a => w033612 _ a
  have w197245 : ∀ i τ, (derivative (∏ σ, (X - C (T.w456816 i σ)))).eval (T.w456816 i τ) = T.g' i τ := fun i τ => by
    have := w191590 _ _ (T.w456816 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, w189047.g', ← this]
    simp
  have hΘ : ∀ i, w130144 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.w456816 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * w119870⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((w029608 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact w796526 w862524 (hconst l) (by norm_num)
    · refine w911683 fun a => ?_
      rw [w269025, map_zero, w575709, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (w034648.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, v479433, derivative_map, w269025, w575709, w197245]
      show (T.ia i a).coeff 0 * w119870⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact w796526 w862524 (w239111 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let w542826 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.w891608 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (w542826 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (w542826 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => v588356 fun a => T.z i (T.s i a)
  have w903077 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => w033612 _ a
  have w925595 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [w269025, w575709]; exact w191590 _ _ (T.w456816 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [w269025, w575709]; exact w191590 _ _ (T.w456816 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, w130144 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    w600776 w862524 x' _ (natDegree_map_le.trans ((w424178 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, w130144 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    w600776 w862524 x' _ (natDegree_map_le.trans ((w424178 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have w512847 : ∀ i, w130144 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = w119870 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (w034648.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * w119870⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact w796526 w862524 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact w796526 w862524 (((w862524 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact w796526 w862524 (w390933 w862524 x' 0) (by push_cast; positivity)
    · refine w911683 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, w925595, hpL, w903077]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, v479433, w925595, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * w119870⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * w119870⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, v479433 (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * w119870⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * w119870⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * w119870⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact w796526 w862524 (hmul' _ _ _ _ (hinv _) (w766820 (hL i))) (by push_cast; linarith)
    · exact w796526 w862524 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have w573381 : w130144 p K n x 1 (WittVector.teichmuller p fun _ : A => w119870) := hx (.inr (.inl 1))
  have w798851 := w963804 w862524 w353937 hn x (fun _ => w119870) u (funext fun _ => mul_inv_cancel₀ hvp) w573381 Y (fun j => hx _)
    Z c₂ w512847 R k w568087 w937202 w565847
  have w396826 := v027533 w862524 (w171950 hn (hx (.inr (.inl 2)))) q
  have w920957 := v027533 w862524 (w171950 hn w573381) (w568087 * q)
  rw [w185539] at w396826
  rw [Nat.cast_mul, mul_assoc, w185539, mul_one] at w920957
  have hW := (w862524 p K n _ _ x).2.2.1 _ _ _ _ ((w862524 p K n _ _ x).2.2.1 _ _ _ _ w396826 w920957) w798851
  obtain ⟨w801913, hQW, w608196⟩ := Submodule.mem_map.1 (v824598 w862524 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, w475049]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) w568087,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * w568087)]))
  have w752705 : ∀ a, ev K _ x w801913 a = (T.w705934 a).coeff 0 ^ q * w119870 ^ (w568087 * q) * (w119870 ^ (c₂ * w568087 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun w608196 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, w606511]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, v220501, w212604, t, st]
    · exact w903077 i a
  have htrace := w662753 w862524 w703352 hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have w428092 : (∏ a, (X - C (T.w580876 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← w428092, coeff_map, ← hl]
      exact w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.w580876 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l)) w801913 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := w694793 (Or.inl rfl)
  have w867565 := v027533 w862524 (w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l₀)) q
  rw [w185539, hl₀] at w867565
  refine ⟨T.w733006.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x w801913 a,
    v824598 w862524 ((w862524 p K n _ _ r).2.2.1 _ _ _ _ w867565 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.w705934 a).coeff 0 * T.β.coeff 0 * w119870 ^ ((c₂ + 1) * w568087 + 1) := fun a => by
    rw [← (w034648.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148]
  have w012387 : w119870 = T.w733006.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff w034648.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * w119870 ^ q * ev K _ x w801913 a := fun a => by
    rw [w752705 a, hc₀ a, hbe a]
    ring
  have w613992 : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * w119870 ^ q = c₀ * (T.w733006.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [w012387, mul_pow, w613992]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end w439130.w966260.Loc
