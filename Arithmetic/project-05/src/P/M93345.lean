import P.M44166
import P.M98138
import P.M67743
import P.M00067

section

open w403962.w732699
namespace w595962

open Matrix

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w412826 (q : ℚ) : IsOfFinOrder (w244397 q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← w262027, ← w487193 q.num,
      ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem w749153 {a b : w340506 (Fin g)} (ha : w221534 a)
    (hb : w221534 b) (k : ℤ) :
    IsOfFinOrder (w244397 (k * w040172 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := w699023 l l'
  rw [← h₂, ← h₄, w478646, w844390] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * w040172 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have w271445 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert w412826 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem w739495 (h : w021954 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g →
    ℤ) × (Fin g → ℤ)) (b : v892385 (Fin g) 2) :
    ∃ (u : ℂ) (r : v892385 (Fin g) M), IsOfFinOrder u ∧
      w360844 1 (w680086 b) (w498431 Ω) (v422919 M l) = u * w071700 M Ω r := by
  obtain ⟨n, r, e⟩ := w480518 h M₀ hM l b
  refine ⟨_, r, ?_, (w944069 h _ b).symm.trans e⟩
  rw [← w262027]
  simpa using w412826 (n * (1 / M ^ (2 : ℕ)))

theorem w010727 (h : w021954 Ω) (c : v892385 (Fin g) 8) :
    w071700 8 Ω c = w244397 (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * w252331 Ω c := by
  have e := w944069 h 0 c
  simp only [w360844, w497796, zero_add, Complex.ofReal_zero, mul_zero,
    w922061, one_mul, v779970, v761929, of_apply] at e
  simp only [w071700, ← e, w767398, w244397, Option.elim, one_mul, ← tsum_mul_left, w252331]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [w680086, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [w903786]; push_cast; ring

theorem w321539 (h : w021954 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : v892385 (Fin g) M) :
    ∃ (u : v892385 (Fin g) 2 → ℂ) (s : _ → v892385 (Fin g) M) (t : _ → v892385 (Fin g) 8),
      (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * w071700 M Ω r ^ 4 = ∑ d, u d * (w071700 M Ω (s d) * w252331 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : v892385 (Fin g) 2 → ℚ, ∀ a : Fin 4 → w882018 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i,
        w498431 Ω (w940000 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, w244397 (c b + w126535 (w560311 b) (∑ j, a j) : ℚ) * ∏ i,
          w498431 Ω (w940000 (a i + w560311 b)) :=
          (w280147 h two_ne_zero).w833144
  have e := hc ![w560311 r + w560311 r, 0, 0, 0]
  have w755921 : ((2 : ℕ) : ℚ)⁻¹ • (w560311 r + w560311 r) = w560311
    r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : w498431 Ω (w940000 (-w560311 r)) = w498431 Ω
    (w940000 (w560311 r)) := (w280147 h two_ne_zero).even _
  have real {m : ℕ} (b : v892385 (Fin g) m) :
    w940000 (w560311 b) = w680086 b := by
      ext <;> simp [w940000, w560311, w680086]
  have sum (b : v892385 (Fin g) 2) :
    w940000 (w560311 r + w560311 r + w560311 b) = v422919 M
    (w881019 r + w881019 r) + w680086 b := by
    rw [v422919, w340534, smul_add, ← w881204]
    ext <;> simp [w940000, w560311, w680086]
  have zero : v422919 (ν := Fin g) 8 0 = 0 := by rw [v422919, w677266, smul_zero]
  choose u s hu k using w739495 h M₀ hM (w881019 r + w881019 r)
  choose u' t hu' k' using w739495 h (M := 8) (by decide) (by decide) 0
  simp only [zero, w360844, w497796, zero_add, Complex.ofReal_zero, mul_zero,
    w922061, one_mul,
    w010727 h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, w755921, add_sub_cancel_right,
    zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d =>
    ((w412826 (c d + w126535 (w560311 d)
      (w560311 r + w560311 r))).mul
      ((w749153 (w853369 d)
    (b := v422919 M (w881019 r + w881019 r)) ⟨M, _, M₀,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (w412826 (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)),
        ?_⟩
  rw [w071700, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : w498431 Ω (v422919 M (w881019 r + w881019 r) + w680086 d) =
      w244397 ((-1 : ℤ) * w040172 (w680086 d)
        (v422919 M (w881019 r + w881019 r))) * (u d * w071700 M Ω (s d)) := by
    rw [← k, w360844, ← mul_assoc, ← w928827]
    simp [w922061]
  rw [this]
  ring

end w595962

end

section

open w403962.w738372
namespace w595962

open Height Module

variable {L L' K α β γ δ ε : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Field K]
    [NumberField K]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

theorem w214666 (i : L →+* ℂ) (i' : L' →+* ℂ) {x : α → ℂ} (hx : ∀ a,
    IsAlgebraic ℚ (x a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ) (f : L →+* K) (f' : L' →+* K)
      (y : α → K),
      (∀ a, j (f a) = i a) ∧ (∀ a, j (f' a) = i' a) ∧ ∀ a, j (y a) = x a := by
  have := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finiteDimensional
  have := (AlgEquiv.ofInjectiveField i'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := ‹_›
  have : FiniteDimensional ℚ i'.toRatAlgHom.fieldRange := ‹_›
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range x)
    (Set.forall_mem_range.2 fun a => (hx a).isIntegral)
  let E := i.toRatAlgHom.fieldRange ⊔ i'.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ
    (Set.range x)
  exact ⟨E, inferInstance, .of_module_finite ℚ _, E.subtype,
    i.codRestrict E fun a => (le_sup_left.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    i'.codRestrict E fun a => (le_sup_right.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    fun a => ⟨x a, (le_sup_right : _ ≤ E) (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem w476928 [Nonempty δ] {x : α → K} {y : β → K} (hy : y ≠ 0)
    (h : ∀ (v : AbsoluteValue K ℝ) (D : ℝ), (∀ (u f : δ → K) (B : ℝ), (∀ d, IsOfFinOrder (u d)) →
      (∀ d, v (f d) ≤ B) →
      v (∑ d, u d * f d) ≤ D * B) → 0 ≤ D → ∀ a, ∃ b, v (x a) ≤ D * v (y b)) :
    logHeight x ≤ finrank ℚ K * Fintype.card δ + logHeight y := by
  have one (v : AbsoluteValue K ℝ) {u f : K} (hu : IsOfFinOrder u) : v (u * f) = v f := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
    rw [map_mul, (pow_eq_one_iff_of_nonneg (v.nonneg _) n₀.ne').1 (by
      rw [← map_pow, e, map_one]), one_mul]
  have up (v : AbsoluteValue K ℝ) (b) : v (y b) ≤ ⨆ b, v (y b) :=
    Finite.le_ciSup_of_le (f := fun b => v (y b)) b le_rfl
  refine (w519088 hy (N := Fintype.card δ) (Nat.one_le_cast.2 Fintype.card_pos)
    (fun v a => ?_)
    fun v w573381 a => ?_).trans (by gcongr; exact Real.log_le_self (by positivity))
  · obtain ⟨b, k⟩ := h v (Fintype.card δ) (fun u f B hu k => (v.sum_le _ _).trans (by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun d _ =>
        (one v (hu d)).trans_le (k d))) (by positivity) a
    exact k.trans (by gcongr; exact up v b)
  · obtain ⟨b, k⟩ := h v 1 (fun u f B hu k => Finset.sum_induction_nonempty _ (v · ≤ 1 * B)
      (fun s t a b => (w573381 s t).trans (max_le a b)) Finset.univ_nonempty fun d _ =>
        (one v (hu d)).trans_le ((k d).trans_eq (one_mul _).symm)) zero_le_one a
    exact (k.trans_eq (one_mul _)).trans (up v b)

private theorem w768552 [Nonempty δ] {θ : γ → K} {w : β →
    K} (hw : w ≠ 0) {m : K} (m₀ : m ≠ 0)
    {u : γ → δ → K} (hu : ∀ r d, IsOfFinOrder (u r d)) {s : γ → δ → γ} {t : γ → δ → β}
    (h : ∀ r, m * θ r ^ 4 = ∑ d, u r d * (θ (s r d) * w (t r d) ^ 3)) :
    logHeight θ ≤ finrank ℚ K * Fintype.card δ + logHeight w := by
  have := w476928 (δ := δ) (x := m • θ ^ 3) (y := w ^ 3) (fun e =>
    hw (pow_eq_zero_iff three_ne_zero |>.1 e))
    fun v D sum D₀ a => by
      have := Nonempty.intro a
      have := (Function.ne_iff.1 hw).nonempty
      obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
      obtain ⟨b, hb⟩ := Finite.exists_max fun b => v (w b)
      have k := sum (u r) (fun d => θ (s r d) * w (t r d) ^ 3) (v (θ r) * v (w b) ^ 3)
        (hu r) fun d => by
        rw [map_mul, map_pow]
        gcongr
        exacts [hr _, hb _]
      rw [← h, map_mul, map_pow] at k
      refine ⟨b, ?_⟩
      simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
      refine le_trans (b := v m * v (θ r) ^ 3) (by gcongr; exact hr a) ?_
      rcases (v.nonneg (θ r)).eq_or_lt with z | p
      · rw [← z, zero_pow three_ne_zero, mul_zero]
        positivity
      · exact le_of_mul_le_mul_left (by linarith) p
  rw [logHeight_smul_eq_logHeight _ m₀, logHeight_pow, logHeight_pow] at this
  push_cast at this
  linarith [show (0 : ℝ) ≤ finrank ℚ K * Fintype.card δ by positivity]

theorem w917142 [Nonempty ε] {θ : γ → K} (hθ : θ ≠ 0) {x : α → K} {n : ℕ} {u : α → ε →
    K}
    (hu : ∀ a d, IsOfFinOrder (u a d)) {s : α → ε → Fin n → γ} (h : ∀ a, x a = ∑ d, u a d * ∏ i,
      θ (s a d i)) :
    logHeight x ≤ finrank ℚ K * Fintype.card ε + n * logHeight θ := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.1 hθ
  rw [← logHeight_pow]
  refine w476928 (Function.ne_iff.2 ⟨r₀, pow_ne_zero n hr₀⟩) fun v D sum _ a => ?_
  have := Nonempty.intro r₀
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
  refine ⟨r, h a ▸ sum _ _ _ (hu a) fun d => ?_⟩
  rw [map_prod, Pi.pow_apply, map_pow]
  exact (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hr _).trans_eq (by simp)

theorem w706390 [Nonempty δ] [Nonempty ε] (i : L →+* ℂ) (i' : L' →+* ℂ) {y : α →
    L} {w : β → L'}
    (hw : w ≠ 0) {θ : γ → ℂ} (hθ : θ ≠ 0) {m n : ℕ} (m₀ : m ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ r, ∃ (u : δ → ℂ) (s : δ → γ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧
      m * θ r ^ 4 = ∑ d, u d * (θ (s d) * i' (w (t d)) ^ 3))
    (h' : ∀ a, ∃ (u : ε → ℂ) (s : ε → Fin n → γ), (∀ d, IsOfFinOrder (u d)) ∧
      c * i (y a) = ∑ d, u d * ∏ k, θ (s d k)) :
    logHeight y / finrank ℚ L ≤ Fintype.card ε + n *
      (Fintype.card δ + logHeight w / finrank ℚ L') := by
  choose u s t hu h using h
  choose u' s' hu' h' using h'
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have m₁ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have alg := w667191 (y := θ) fun r =>
    ⟨fun d => (m : ℂ)⁻¹ * (u r d * i' (w (t r d)) ^ 3), s r,
    fun d => (isAlgebraic_natCast m).inv.mul ((root (hu r d)).mul
      (((Algebra.IsAlgebraic.isAlgebraic _).algHom i'.toRatAlgHom).pow 3)), by
    rw [← inv_mul_cancel_left₀ m₁ (θ r ^ 4), h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring⟩
  obtain ⟨K, _, _, j, f, f', z, hf, hf', hz⟩ := w214666 i i'
    (x := Sum.elim θ (Sum.elim (Function.uncurry u) (Function.uncurry u')))
    (by rintro (r | ⟨r, d⟩ | ⟨a, d⟩); exacts [alg r, root (hu r d), root (hu' a d)])
  have fin {a} (k : IsOfFinOrder (j a)) : IsOfFinOrder a :=
    (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 k
  have k₁ := w768552 (θ := fun r => z (.inl r)) (w := fun b => f' (w b)) (m := m)
    (fun e => hw (funext fun b => (map_eq_zero f').1 (congrFun e b))) (Nat.cast_ne_zero.2 m₀)
    (u := fun r d => z (.inr (.inl (r, d)))) (fun r d => fin (hz _ ▸ hu r d)) (s := s) (t := t)
    fun r => j.injective (by simpa [hz, hf'] using h r)
  have k₂ := w917142 (θ := fun r => z (.inl r))
    (fun e => hθ (funext fun r =>
      (hz (.inl r)).symm.trans ((congrArg j (congrFun e r)).trans (map_zero j))))
    (u := fun a d => z (.inr (.inr (a, d)))) (fun a d => fin (hz _ ▸ hu' a d)) (s := s') fun _ =>
      rfl
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← w569378 f, ← w569378 f', div_le_iff₀ d₀, add_mul,
    mul_assoc, add_mul, div_mul_cancel₀ _ d₀.ne']
  refine le_trans (le_of_eq_of_le ?_ k₂) (by
    nlinarith [mul_le_mul_of_nonneg_left k₁ (Nat.cast_nonneg n)])
  rcases eq_or_ne y 0 with rfl | hy
  · exact congrArg _ (funext fun a => j.injective (by simpa [hz] using h' a))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
  obtain ⟨c, rfl⟩ : ∃ b, j b = c :=
    ⟨(∑ d, z (.inr (.inr (a, d))) * ∏ k, z (.inl (s' a d k))) / f (y a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h']
    simp [hz]⟩
  rw [← logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀)]
  exact congrArg _ (funext fun a => j.injective (by simpa [hz, hf] using h' a))

end w595962

end
