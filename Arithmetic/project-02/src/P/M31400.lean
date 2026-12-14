module
public import P.M98458
public import P.M56525
public import P.M41897
public import P.M46104

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {φ k : Type} [Field k] [IsAlgClosed k]

def w972627.w613665 (c : w972627 s φ) (p : ℕ) (f : φ) (l : Fin (w406514 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (w406514 s.σ.g 4)) (i : w962455 s.σ.g) : w852238 s.σ.g → ℕ :=
  ∑ n, Pi.single (s.w158312 (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.w986759 f l j

theorem w972627.w006093 (c : w972627 s φ) (p : ℕ) (f : φ) (l : Fin (w406514 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (w406514 s.σ.g 4)) (i : w962455 s.σ.g) :
    ∑ j, c.w613665 p f l τ i j ≤ m + 1 + p + p * (Fintype.card (w852238 s.σ.g) * s.w252263) := by
  have w240005 : ∀ (a : w852238 s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : w852238 s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have w734427 : ∑ j, p * (c.w986759 f l j : ℕ) ≤ p * (Fintype.card (w852238 s.σ.g) * s.w252263) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.w986759 f l j).isLt.le).trans ?_)
    simp
  simp only [w972627.w613665, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [w240005, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem w515303 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem w032506 {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace w189896

variable (t : w189896 s φ k) (c : w972627 s φ) (C : w478571 t.base.core)

abbrev w389630 (a : Fin (w406514 s.σ.g 4)) : C.K :=
  t.base.w056143 C ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩

def w938631 (f : φ) : v921748 k C.K → C.K :=
  ∑ l, (t.base.w622650 * t.base.w389306 ^ (8 * c.ε f) * t.M f l) •
    w476907 k C.ξ 4 (t.base.w384502 C (c.line f l))
      (t.base.w906116 C (c.line f l) ^ 4 *
        ∏ j, t.base.w116414 C (t.classes.scale f) (c.line f l) j ^ (c.w986759 f l j : ℕ)) (c.index f l)

variable {t c} (h : t.w776169 c)
include h

omit [IsAlgClosed k] in
private theorem w776169.w844607 : t.base.w389306 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.w673934

omit [IsAlgClosed k] in
private theorem w776169.w916935 (n : ℕ) : t.base.q ^ n * t.base.w389306 ^ n = 1 := by
  rw [← mul_pow, h.base.w673934, one_pow]

omit [IsAlgClosed k] in
private theorem w776169.w602498 (f : φ) (a : Fin (w406514 s.σ.g 4)) :
    t.classes.scale f (s.w158312 a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.w844607 (by rw [← h.w336860 f a, h0, mul_zero])

private theorem w776169.w033274 (f : φ) (l a : Fin (w406514 s.σ.g 4)) :
    w081683 k C.ξ (t.w389630 C a • w476907 k C.ξ 4 (t.base.w384502 C (c.line f l))
      (t.base.w906116 C (c.line f l) ^ 4 *
        ∏ j, t.base.w116414 C (t.classes.scale f) (c.line f l) j ^ (c.w986759 f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.w158312 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.w818079 f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.w116414 C sc η
  set T := t.base.w384502 C η
  set μ := t.base.w906116 C η
  have hx := t.base.w605801 C
  have hT : w903725 k T := h.base.w646933 C η
  have hD : w093574 k C.ξ T ≠ 0 := (w646193 hx).1 hT
  have w890153 := h.w602498 f a
  have hu : u (s.w158312 a) * w093574 k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.w158312 a)) * t.w389630 C a * μ ^ 4 :=
    h.base.w811234 C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.w818079 f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.w818079 f l a)) :=
    (h.base.w462940 C (h.classes f η (c.w138903 f l))).trace (c.w818079 f l a)
  have w728137 : ∏ j, u j ^ (c.w818079 f l a j : ℕ) = u (s.w158312 a) * ∏ j, u j ^ (c.w986759 f l j : ℕ) := by
    simp_rw [c.w472522, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.w389630 C a / w093574 k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.w986759 f l j : ℕ)) =
      algebraMap k C.K (sc (s.w158312 a))⁻¹ * ∏ j, u j ^ (c.w818079 f l a j : ℕ) := by
    rw [w728137, map_inv₀]
    have w553095 : algebraMap k C.K (sc (s.w158312 a)) ≠ 0 := (_root_.map_ne_zero _).2 w890153
    field_simp
    linear_combination (-(∏ j, u j ^ (c.w986759 f l j : ℕ))) * hu
  rw [w984170 hx hT (h' := t.w389630 C a / w093574 k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact w032506 hH _),
    coeff_smul, smul_eq_mul]

theorem w776169.w007218 (f : φ) :
    w632560 k C.ξ (t.w389630 C) (fun a => if a = c.pivot then 1 else 0) (t.w938631 c C f) := by
  have hx := t.base.w605801 C
  refine ⟨Submodule.sum_mem _ fun l _ => w097832 (w344640 _ _ _ _ _) _, fun a => ?_⟩
  rw [w189896.w938631, w342572 hx (fun l => w344640 _ _ _ _ _)]
  simp_rw [h.w033274 C f]
  have w890153 := h.w602498 f a
  have e : ∀ l, t.base.w622650 * t.base.w389306 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.w158312 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.w818079 f l a)).coeff (c.index f l)) =
      t.base.w622650 * t.base.w389306 ^ (8 * c.ε f) * (t.classes.scale f (s.w158312 a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.w818079 f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.w622650) * (t.base.q ^ (8 * c.ε f) * t.base.w389306 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.w158312 a) * (t.classes.scale f (s.w158312 a))⁻¹) := by ring
      _ = 1 := by rw [h.base.w640317, h.w916935, mul_inv_cancel₀ w890153, one_mul, one_mul]
  · rw [mul_zero]

private theorem w776169.w817326 {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (w406514 s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (w406514 s.σ.g 4)) (i : w962455 s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.w384502 C (c.line f l)⟯ C.K
        (∏ j, t.base.w116414 C (t.classes.scale f) (c.line f l) j ^ c.w613665 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.w384502 C (c.line f l))) Q) :
    w081683 k C.ξ (((∏ n, t.w389630 C (τ n)) * t.base.w056143 C i) •
        w476907 k C.ξ 4 (t.base.w384502 C (c.line f l))
          (t.base.w906116 C (c.line f l) ^ 4 *
            ∏ j, t.base.w116414 C (t.classes.scale f) (c.line f l) j ^ (c.w986759 f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.w116414 C sc η
  set T := t.base.w384502 C η
  set μ := t.base.w906116 C η
  set E := ∏ j, u j ^ (c.w986759 f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.w605801 C
  have hT : w903725 k T := h.base.w646933 C η
  have hD : w093574 k C.ξ T ≠ 0 := (w646193 hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.w988359 C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w098009 : ∀ b, t.w389630 C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.w158312 b) * w093574 k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.w158312 b) * w093574 k C.ξ T ^ 4 = a (sc (s.w158312 b)) * t.w389630 C b * μ ^ 4 :=
      h.base.w811234 C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.w158312 b) = 1 := by
      have h2 : t.θ f b * sc (s.w158312 b) = t.base.w389306 ^ (8 * c.ε f) := h.w336860 f b
      rw [mul_right_comm, h2, mul_comm, h.w916935]
    calc t.w389630 C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.w158312 b)) * t.w389630 C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.w158312 b)) * t.w389630 C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.w056143 C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * w093574 k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * w093574 k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.w056143 C i * μ ^ i.1.1 :=
      h.base.w811234 C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.w389306 ^ (c.A * c.ε f) := h.w505449 f i hi hi'
      rw [h2, h.w916935]
    calc t.base.w056143 C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.w056143 C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.w056143 C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have w728137 : (∏ n, t.w389630 C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.w158312 (τ n))) *
        w093574 k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [w098009, map_mul]
  have w952903 : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.w857466 C sc η
    have h2 : sc (.inr true) = 1 := h.w475453 f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.w613665 p f l τ i j =
      (∏ n, u (s.w158312 (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [w972627.w613665, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [w515303, pow_one, w952903, pow_mul', Finset.prod_pow]
    rfl
  have w137697 : (∏ n, t.w389630 C (τ n)) * t.base.w056143 C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.w613665 p f l τ i j) * w093574 k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have w717726 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, w717726 μ, w717726 (w093574 k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.w056143 C i * μ ^ i.1.1) *
        w728137 +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.w158312 (τ n))) * w093574 k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.w389630 C (τ n)) * t.base.w056143 C i /
      w093574 k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, w137697, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact w032506 hQ _
  rw [w468850 p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem w776169.w509505 {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (w406514 s.σ.g 4)) (i : w962455 s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (w406514 s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.w384502 C (c.line f l)⟯ C.K
        (∏ j, t.base.w116414 C (t.classes.scale f) (c.line f l) j ^ c.w613665 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.w384502 C (c.line f l))) (Q l)) :
    w081683 k C.ξ (((∏ n, t.w389630 C (τ n)) * t.base.w056143 C i) • t.w938631 c C f ^ p) =
      t.v490912 c f ^ p * ((t.base.w389306 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.w605801 C
  have key : (t.base.w389306 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.w389306 ^ c.ε f) ^ p * (t.base.w389306 ^ c.ε f) ^ r := by
    have e1 : (t.base.w389306 ^ (8 * c.ε f)) ^ p =
        t.base.w389306 ^ (c.ε f * (8 * m + c.A)) * ((t.base.w389306 ^ c.ε f) ^ p * (t.base.w389306 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.w389306 ^ c.ε f) ^ p * (t.base.w389306 ^ c.ε f) ^ r) *
      h.w916935 (c.ε f * (8 * m + c.A))
  rw [w189896.w938631, w471576 p hx (fun l => w344640 _ _ _ _ _), w189896.v490912,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.w817326 C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.w622650 ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end w189896

end w439130.w250134
