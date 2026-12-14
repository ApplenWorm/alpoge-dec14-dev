import P.M50493

namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : w340506 n → ℂ} {m : ℕ}

section

theorem w667545 (k : ℤ) : w244397 k = (-1) ^ k := by
  rw [w244397, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem w205253 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : w244397 s = w244397 t := by
  rw [h, w928827, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, w667545, _root_.zpow_mul]
  simp

theorem w490886 (r : ℚ) : IsAlgebraic ℚ (w244397 r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [w244397, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : w340506 n) (l l' : (n → ℤ) × (n → ℤ))

theorem w626434 :
    w040172 (a + b) c = w040172 a c + w040172 b c := by
      simp [w040172]; ring

theorem w685715 :
    w040172 a (b + c) = w040172 a b + w040172 a c := by
      simp [w040172]; ring

theorem w478646 (t : ℝ) : w040172 (t • a) b = t * w040172 a b := by
  simp [w040172]; ring

theorem w844390 (t : ℝ) : w040172 a (t • b) = t * w040172 a b := by
  simp [w040172]; ring

theorem w684154 : w040172 (-a) b = -w040172 a b := by
  simp [w040172]; ring

theorem w925503 : w040172 a b = -w040172 b a := by
  simp [w040172, dotProduct_comm]

theorem w077657 : w040172 a a = 0 := by
  simp [w040172, dotProduct_comm]

theorem w699023 :
    w040172 (w099752 l) (w099752 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [w040172, w099752, dotProduct]

omit [Fintype n] in
theorem w340534 : w099752 (l + l') = w099752 l + w099752 l' := by
  ext <;> simp [w099752]

omit [Fintype n] in
theorem w896139 (k : ℤ) : w099752 (k • l) = (k : ℝ) • w099752 l := by
  ext <;> simp [w099752]

omit [Fintype n] in
theorem w677266 : w099752 (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [w099752]

theorem w886934 (F : w340506 n → ℂ) : w360844 1 0 F = F := by
  funext a; simp [w360844, w040172, w244397]

theorem w001789 (z : ℂ) (F : w340506 n → ℂ) :
    w360844 1 a (z • F) = z • w360844 1 a F := by
  funext a; simp [w360844]; ring

theorem w823110 {ι : Type} (s : Finset ι) (F : ι → w340506 n → ℂ) :
    w360844 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, w360844 1 a (F i) := by
  funext a; simp [w360844, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : w340506 n}

theorem w545310 (l : (n → ℤ) × (n → ℤ)) :
    w221534 (w099752 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem w850087 (ha : w221534 a) (hb : w221534 b) :
    w221534 (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [w340534, w896139, w896139, ← h₂, ← h₄]
  push_cast
  module

theorem w627107 (ha : w221534 a) (k : ℤ) :
    w221534 ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [w896139, ← h₂, smul_comm]⟩

theorem w881204 (b : v892385 n m) :
    w680086 b = (m : ℝ)⁻¹ • w099752 (w881019 b) := by
  ext <;> simp [w680086, w099752, w881019, div_eq_inv_mul]

theorem w182677 (b : v892385 n m) :
    ∃ l, (m : ℝ) • w680086 b = w099752 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, w677266]⟩
  · exact ⟨w881019 b, by
      rw [w881204, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem w853369 (b : v892385 n m) :
    w221534 (w680086 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [w881204]; simp [h, w677266]⟩
  · exact (w182677 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem w158364 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : v892385 n m, ∀ c, ∃ l', w881019 c + l = w881019 (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem w946290 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : v892385 n m, φ (w881019 c + l) = ∑ c : v892385 n m, φ (w881019 c) := by
  obtain ⟨r, hr⟩ := w158364 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : v892385 n m => φ (w881019 c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem w547134 {a b : w340506 n} (ha : w221534 a)
    (hb : w221534 b) (k : ℤ) :
    IsAlgebraic ℚ (w244397 (k * w040172 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := w699023 l l'
  rw [← h₂, ← h₄, w478646, w844390] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * w040172 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have w271445 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert w490886 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem w886464 [NeZero m] {c : v892385 n m} (hc : c ≠ 0) :
    ∑ b : v892385 n m,
      w244397 (-2 * w040172 (w680086 b) (w099752 (w881019 c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      w040172 (w099752 l) (w099752 (w881019 c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [w699023]; simp [w881019]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [w699023]; simp [w881019]⟩
  have k := w946290 (m := m) (fun l =>
    w244397 (-2 * w040172 ((m : ℝ)⁻¹ • w099752 l) (w099752 (w881019 c))))
    (fun l l' => w205253 (-(l'.1 ⬝ᵥ (w881019 c).2 - l'.2 ⬝ᵥ (w881019 c).1)) (by
      rw [w340534, w896139, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        w626434, w699023]
      push_cast
      ring)) l
  simp only [w340534, smul_add, w626434, ofReal_add, mul_add, w928827,
    ← Finset.sum_mul,
    ← w881204] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [w478646, x₁, w244397, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def w007435 (l : (n → ℤ) × (n → ℤ)) (F : w340506 n → ℂ) : w340506 n → ℂ :=
  w244397 (l.1 ⬝ᵥ l.2 : ℤ) • w360844 1 (w099752 l) F

theorem w617406 (l l' : (n → ℤ) × (n → ℤ)) (F : w340506 n → ℂ) :
    w360844 1 (w099752 l) (w007435 l' F) = w244397
      (l.1 ⬝ᵥ l.2 : ℤ) • w007435 (l' + l) F := by
  rw [w007435, w007435, w001789, w089151,
    smul_smul, smul_smul, ← w928827, ← w928827, w340534, add_comm (w099752 l),
    w699023]
  congr 1
  refine w205253 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem w594460 (hm : Even m) (hl : ∀ l,
    w360844 1 ((m : ℝ) • w099752 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : w007435 (l + (m : ℤ) • l') F = w007435 l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [w007435, ← hl l', w089151, smul_smul, ← w928827]
  rw [w007435, w340534, w896139, Int.cast_natCast,
    w478646, w699023]
  congr 1
  refine w205253 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def w377745 (b : v892385 n m) (F : w340506 n → ℂ) : w340506 n → ℂ :=
  ∑ c : v892385 n m,
    w244397 (-2 * w040172 (w680086 b)
    (w099752 (w881019 c))) • w007435 (w881019 c) F

theorem w929528 [NeZero m] :
    ∑ b : v892385 n m, w377745 b F = (Fintype.card (v892385 n m) : ℂ) • F := by
  simp only [w377745]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, w886464 hc, zero_smul]) (by simp)]
  have : w881019 (0 : v892385 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, w007435, w677266, w886934, w040172,
    w922061]

theorem w783622 [NeZero m] (h : w021954 Ω) (hm : Even m)
    (hF : w547856 Ω 1 F)
    (hl : ∀ l, w360844 1 ((m : ℝ) • w099752 l) F = F) (b : v892385 n m) :
    ∃ c : ℂ, w377745 b F = c • w360844 1 (w680086 b) (w498431 Ω) := by
  have h₁ : w547856 Ω 1 (w377745 b F) :=
    Finset.sum_induction _ _ (fun _ _ => w547856.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.w360844 h _).smul _).smul _
  obtain ⟨u, hu⟩ := w182677 b
  have h₂ : ∀ l, w360844 1 (w099752 l) (w377745 b F) = w244397
    (l.1 ⬝ᵥ l.2 : ℤ) • w244397 (2 * w040172 (w680086 b)
    (w099752 l)) • w377745 b F := by
    intro l
    rw [w377745, w823110, ← w946290 (fun c =>
      w244397 (-2 * w040172 (w680086 b) (w099752 c)) • w007435 c F)
        (fun c c' => by
      rw [w594460 hm hl]
      congr 1
      refine w205253 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [w340534, w896139, w685715, w844390,
        ← w478646, Int.cast_natCast, hu,
        w699023]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w001789, w617406, smul_comm,
      smul_smul (w244397 (2 * _)), ← w928827, w340534, w685715]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.w856725 (h₁.w360844 h (-w680086 b)) fun l => by
    have e := congrArg (w360844 1 (-w680086 b)) (h₂ l)
    rw [w089151, w001789, w001789,
      w667545, smul_comm, ← inv_smul_eq_iff₀ (w232323 _)] at e
    rw [← e, w089151, add_comm, smul_smul,
      w925503 (w099752 l), w684154]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w232323 _), ← w928827]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w001789, ← hc, w089151, w684154,
    w077657, add_neg_cancel, w886934]
  simp [w922061]

end

theorem w021954.w358674 (h : w021954 Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : w547856 Ω 1 F)
    (hl : ∀ l, w360844 1 ((m : ℝ) • w099752 l) F = F) :
    ∃ c : v892385 n m → ℂ, F = ∑ b, c b • w360844 1 (w680086 b)
      (w498431 Ω) := by
  have := NeZero.mk h0
  choose c hc using w783622 h hm hF hl
  have k : (Fintype.card (v892385 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (v892385 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, w929528, inv_smul_smul₀ k]

theorem w021954.w793725 (h : w021954 Ω)
    (h' : w021954 Ω') (h0 : m ≠ 0) (c : ℂ) :
    w456002 m Ω 0 = c • w456002 m Ω' 0 ↔
    ∀ l, w498431 Ω ((m : ℝ)⁻¹ • w099752 l) = c * w498431 Ω'
      ((m : ℝ)⁻¹ • w099752 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, w456002 m W 0 b = w498431 W (w680086 (n := n) b) :=
    fun W b => by simp [w456002, w360844, w040172, w922061]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, w881204, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := w158364 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show w881019 (0 : v892385 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.w065110 l') (w680086 r)
  have k₃ := congrFun (h'.w065110 l') (w680086 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, w340534, w896139, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← w881204]
  simp only [w360844, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (w232323 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end w403962.w732699

namespace w403962.w732699

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : w340506 n → ℂ} {m : ℕ}

noncomputable def w518363 (m : ℕ) (β : w340506 n) (F : w340506 n → ℂ) :
    w340506 n → ℂ :=
  ∑ c : v892385 n m,
    w244397 (-2 * w040172 β (w099752 (w881019 c))) • w007435
    (w881019 c) F

theorem w862701 (hm : Even m) (hl : ∀ l,
    w360844 1 ((m : ℝ) • w099752 l) F = F) {β : w340506 n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = w099752 u) (c c' : (n → ℤ) × (n → ℤ)) :
    w244397 (-2 * w040172 β (w099752 (c + (m : ℤ) • c'))) • w007435
      (c + (m : ℤ) • c') F =
      w244397 (-2 * w040172 β (w099752 c)) • w007435 c F := by
  rw [w594460 hm hl]
  congr 1
  refine w205253 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [w340534, w896139, w685715, w844390,
    ← w478646, Int.cast_natCast, hu,
    w699023]
  push_cast
  ring

theorem w738263 [NeZero m] (h : w021954 Ω) (hm : Even m)
    (hF : w547856 Ω 1 F)
    (hl : ∀ l, w360844 1 ((m : ℝ) • w099752 l) F = F) {β : w340506 n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = w099752 u) :
      ∃ c : ℂ, w518363 m β F = c • w360844 1 β (w498431 Ω) := by
  have h₁ : w547856 Ω 1 (w518363 m β F) :=
    Finset.sum_induction _ _ (fun _ _ => w547856.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.w360844 h _).smul _).smul _
  have h₂ : ∀ l, w360844 1 (w099752 l) (w518363 m β F) =
      w244397 (l.1 ⬝ᵥ l.2 : ℤ) • w244397 (2 * w040172 β (w099752 l)) • w518363 m β
        F := by
    intro l
    rw [w518363, w823110, ← w946290 (fun c =>
      w244397 (-2 * w040172 β (w099752 c)) • w007435 c F)
        (w862701 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w001789, w617406, smul_comm,
      smul_smul (w244397 (2 * _)), ← w928827, w340534, w685715]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.w856725 (h₁.w360844 h (-β)) fun l => by
    have e := congrArg (w360844 1 (-β)) (h₂ l)
    rw [w089151, w001789, w001789,
      w667545, smul_comm, ← inv_smul_eq_iff₀ (w232323 _)] at e
    rw [← e, w089151, add_comm, smul_smul,
      w925503 (w099752 l), w684154]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w232323 _), ← w928827]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w001789, ← hc, w089151, w684154,
    w077657, add_neg_cancel, w886934]
  simp [w922061]

omit [Fintype n] [DecidableEq n] in
theorem w143605 : Function.Injective (w099752 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem w936155 {c c' : v892385 n m} {l : (n → ℤ) × (n →
    ℤ)} (e : w881019 c = w881019 c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end w403962.w732699
