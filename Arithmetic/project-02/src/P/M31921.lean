module
public import P.M82638
public import P.M79188
public import P.M83490

@[expose] public section

noncomputable section
namespace w387988.w430892.w793169
open NumberField MvPolynomial w439130.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def w924144 {n : ℕ} (ω : w473788 ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def w631282 {n : ℕ} (ω : w473788 ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => w185648 ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      w787420 ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def w560409 (ω : w473788 ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def w432388 (Φ : ω.w126505 o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def w111519 (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, w098999 ω lam ξ b β (J m) (τ m)) *
      w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m))

private theorem w842301 (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, w055743, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' w055743).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section w710469

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem w408226 (l : Fin (r + 1)) : ξ l ∈ w631282 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem w008212 (l b : Fin (r + 1)) : ξ l / ξ b ∈ w631282 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem w753118 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    w185648 ξ b β l ∈ w631282 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem w097406 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    w787420 ω lam ξ b β j l ∈ w631282 ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem w761785 (j : Fin n) (a : Fin ω.g) : lam j a ∈ w924144 ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem v616541 {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ w924144 ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem w954403 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    w098999 ω lam ξ b β i t = 1 ∨ w098999 ω lam ξ b β i t = 0 ∨
      ∃ j l, w098999 ω lam ξ b β i t = w787420 ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [w098999])
  · exact Or.inr (Or.inl (by simp [w098999]))
  · exact Or.inr (Or.inl (by simp [w098999]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [w098999]⟩)

end w710469

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : v294081 K F)
  (hG : ∀ g ∈ w631282 ω lam ξ, g ∈ z.A)
include hG

private theorem w668384 {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (w185648 ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := v834441 z (hG _ (w408226 ω ξ lam l)) (hG _ (w408226 ω ξ lam b)) (hG _ (w008212 ω ξ lam l b)) hb
  unfold w185648
  cases β l
  · exact hq
  · rw [cond_true, cond_true, v854966 z (one_mem _) (hG _ (w008212 ω ξ lam l b)), v511997, hq]

private theorem w151206 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    w098999 ω lam ξ b β i t ∈ z.A := by
  rcases w954403 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (w097406 ω ξ lam b β j l)]

private theorem w654691 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (w787420 ω lam ξ b β j l) = ∑ a, w978319 z hk (lam j a) *
      eval₂ (w978319 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (w185648 ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (w008212 ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => v834441 z (hG _ (w408226 ω ξ lam i)) (hG _ (w408226 ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (w753118 ω ξ lam b β l)]
  have w980278 : z.val (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (w185648 ξ b β l) := by
    split_ifs
    exacts [v511997 z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (w921950 z hk _ hq _).1
  unfold w787420
  rw [(v082918 z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [v939105 z (mul_mem (hk _) (hP a)) hL, v939105 z (hk _) (hP a), (w921950 z hk _ hq _).2, ← w734507,
    hqv, w980278]

end Values

private theorem w772498 (Φ : ω.w126505 o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : v294081 K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : w111519 Φ lam q u₀ J) {b : Fin (r + 1)} (w529691 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (w324273 : ∀ i t, w098999 ω lam ξ b β i t ∈ z.A)
    (w817069 : ∀ τ : Fin Φ.n → Fin (r + 2), w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m))) *
      z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m))) := by
  have w728137 : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, w098999 ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, w098999 ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m)) :=
    fun τ => w427006 z _ _ fun m _ => w324273 _ _
  rw [hq b β w529691 hβ, (v082918 z _ _ fun τ _ => mul_mem (w728137 τ).1 (w817069 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [v939105 z (w728137 τ).1 (w817069 τ), (w728137 τ).2]

section w262670

variable {F : Type} [Field F] [NumberField F]

private theorem w717697 {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine w306279.w266678 w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have w295639 : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) w295639

private theorem w139605 {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have w295639 : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) w295639

private theorem w696036 (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem w798140 (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end w262670

theorem w614010 (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : v294081 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ w631282 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ w924144 ω lam, ∀ w : FinitePlace F, w ((R : F) * w978319 z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : w111519 Φ lam q u₀ J) (w004919 : q ∈ z.A)
    (w817069 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (w185648 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have w884877 : w (z.val (ξ o)) = 1 := by rw [Φ.w821796.2.1, v511997, map_one]
  obtain ⟨b, hb, w946843⟩ := w842301 (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have w163283 : 1 ≤ w (z.val (ξ b)) := w884877.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at w163283; linarith
  have w529691 : ξ b ≠ 0 := fun h => hzb (by rw [h, v767216])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, w499597⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [w499597]
    exact decide_eq_false fun h => h.1 hl
  have w984976 : ∀ l, w (z.val (w185648 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (w185648 ξ b β l)) = 1) := by
    intro l
    rw [w668384 z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [w499597]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [w499597]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have w675626 : w (R : F) ≤ 1 := w306279.w439816 w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have w365541 : ∀ j l, w ((R : F) ^ 2 * z.val (w787420 ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [w654691 z hG hk hzb β j l, Finset.mul_sum]
    refine w306279.w266678 w _ _ zero_le_one fun a _ => ?_
    refine w798140 w (hR _ (w761785 ω lam j a) w)
      (w717697 w _ _ _ _ (fun m hm => hR _ (v616541 ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (w984976 l).1
  have w908846 : ∀ i t, w ((R : F) ^ 2 * z.val (w098999 ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases w954403 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [v511997, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) w675626
    · rw [v767216, mul_zero, map_zero]
      exact zero_le_one
    · exact w365541 j l
  have w354342 := w772498 Φ z hq w529691 hβ (w151206 z hG b β) (w817069 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (w098999 ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => w908846 _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m))) *
        z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [w354342, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := w306279.w743080 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => w946843 (fun h0 => hl ((w984976 l).2 (by simp [h0]))) o' ho'⟩

theorem w484971 (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : v294081 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ w631282 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ w924144 ω lam, ∀ v : InfinitePlace F, v (w978319 z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : w111519 Φ lam q u₀ J) (w004919 : q ∈ z.A)
    (w817069 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * w560409 ω R) ^ Φ.n *
        v (z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) := by
  classical
  have w884877 : v (z.val (ξ o)) = 1 := by rw [Φ.w821796.2.1, v511997, map_one]
  obtain ⟨b, hb, -⟩ := w842301 (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have w163283 : 1 ≤ v (z.val (ξ b)) := w884877.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at w163283; linarith
  have w529691 : ξ b ≠ 0 := fun h => hzb (by rw [h, v767216])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with w499597
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w365541 : ∀ j l, v (z.val (w787420 ω lam ξ b β j l)) ≤ w560409 ω R := by
    intro j l
    have w220495 : ∀ a, v (w978319 z hk (lam j a) *
        eval₂ (w978319 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (w185648 ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (w978319 z hk (lam j a)) ≤ R := hR _ (w761785 ω lam j a) v
      have hP : v (eval₂ (w978319 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (w139605 v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (v616541 ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ w221876
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (w185648 ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [w668384 z hG hzb β l]
          exact hx l
      calc v (w978319 z hk (lam j a)) *
            v (eval₂ (w978319 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (w185648 ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) w221876) hL (apply_nonneg v _)
            (mul_nonneg w221876 (mul_nonneg hS0 w221876))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [w654691 z hG hk hzb β j l]
    refine (w696036 v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => w220495 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold w560409
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ w560409 ω R := by
    unfold w560409
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have w908846 : ∀ i t, v (z.val (w098999 ω lam ξ b β i t)) ≤ w560409 ω R := by
    intro i t
    rcases w954403 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [v511997, map_one]
      exact h1B
    · rw [v767216, map_zero]
      linarith
    · exact w365541 j l
  have w354342 := w772498 Φ z hq w529691 hβ (w151206 z hG b β) (w817069 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m))) ≤ w560409 ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (w098999 ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, w560409 ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => w908846 _ _
      _ = w560409 ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := w306279.w710551 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) (w560409 ω R ^ Φ.n) ha
    (fun _ => w354342)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end w387988.w430892.w793169
