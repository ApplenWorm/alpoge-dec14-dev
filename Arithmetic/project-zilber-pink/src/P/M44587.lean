import P.M64908

namespace w242173.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace w561525

theorem w958366 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem w287139 : ex 0 = 1 := by simp [ex]

theorem w714227 (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem w158689 (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem w001669 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, w958366, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, w158689, _root_.zpow_mul]
  simp

theorem w683075 (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem w728276 : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem w668331 : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem w370283 (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem w542873 (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem w985354 : sym (-a) b = -sym a b := by simp [sym]; ring
theorem w129431 : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem w728079 : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem w319795 : sym (w502884 l) (w502884 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, w502884, dotProduct]

omit [Fintype n] in
theorem w240570 : w502884 (l + l') = w502884 l + w502884 l' := by ext <;> simp [w502884]

omit [Fintype n] in
theorem w586524 (k : ℤ) : w502884 (k • l) = (k : ℝ) • w502884 l := by ext <;> simp [w502884]

omit [Fintype n] in
theorem w488219 : w502884 (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [w502884]

theorem w540329 (F : V n → ℂ) : v159054 1 0 F = F := by funext a; simp [v159054, sym, ex]

theorem w006831 (z : ℂ) (F : V n → ℂ) : v159054 1 a (z • F) = z • v159054 1 a F := by
  funext a; simp [v159054]; ring

theorem w760938 {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    v159054 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, v159054 1 a (F i) := by
  funext a; simp [v159054, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem w103710 (l : (n → ℤ) × (n → ℤ)) : IsRat (w502884 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem w080968 (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [w240570, w586524, w586524, ← h₂, ← h₄]
  push_cast
  module

theorem w949402 (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [w586524, ← h₂, smul_comm]⟩

def up (b : w529675 n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem w971033 (b : w529675 n m) : v749107 b = (m : ℝ)⁻¹ • w502884 (up b) := by
  ext <;> simp [v749107, w502884, up, div_eq_inv_mul]

theorem w827110 (b : w529675 n m) : ∃ l, (m : ℝ) • v749107 b = w502884 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, w488219]⟩
  · exact ⟨up b, by rw [w971033, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem w221882 (b : w529675 n m) : IsRat (v749107 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [w971033]; simp [h, w488219]⟩
  · exact (w827110 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem v040221 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : w529675 n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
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

theorem w900144 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : w529675 n m, φ (up c + l) = ∑ c : w529675 n m, φ (up c) := by
  obtain ⟨r, hr⟩ := v040221 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : w529675 n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem w878418 {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := w319795 l l'
  rw [← h₂, ← h₄, w370283, w542873] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have w271445 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert w683075 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem w775305 [NeZero m] {c : w529675 n m} (hc : c ≠ 0) :
    ∑ b : w529675 n m, ex (-2 * sym (v749107 b) (w502884 (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (w502884 l) (w502884 (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [w319795]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [w319795]; simp [up]⟩
  have k := w900144 (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • w502884 l) (w502884 (up c))))
    (fun l l' => w001669 (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [w240570, w586524, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, w728276, w319795]
      push_cast
      ring)) l
  simp only [w240570, smul_add, w728276, ofReal_add, mul_add, w958366, ← Finset.sum_mul,
    ← w971033] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [w370283, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • v159054 1 (w502884 l) F

theorem w587992 (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    v159054 1 (w502884 l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, w006831, w883849, smul_smul, smul_smul, ← w958366, ← w958366, w240570, add_comm (w502884 l),
    w319795]
  congr 1
  refine w001669 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem w193479 (hm : Even m) (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', w883849, smul_smul, ← w958366]
  rw [S, w240570, w586524, Int.cast_natCast, w370283, w319795]
  congr 1
  refine w001669 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : w529675 n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : w529675 n m, ex (-2 * sym (v749107 b) (w502884 (up c))) • S (up c) F

theorem w502575 [NeZero m] : ∑ b : w529675 n m, P b F = (Fintype.card (w529675 n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, w775305 hc, zero_smul]) (by simp)]
  have : up (0 : w529675 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, w488219, w540329, sym, w287139]

theorem w451127 [NeZero m] (h : w421579 Ω) (hm : Even m) (hF : w750543 Ω 1 F)
    (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) (b : w529675 n m) :
    ∃ c : ℂ, P b F = c • v159054 1 (v749107 b) (w385834 Ω) := by
  have h₁ : w750543 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => w750543.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.v159054 h _).smul _).smul _
  obtain ⟨u, hu⟩ := w827110 b
  have h₂ : ∀ l, v159054 1 (w502884 l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (v749107 b) (w502884 l)) • P b F := by
    intro l
    rw [P, w760938, ← w900144 (fun c => ex (-2 * sym (v749107 b) (w502884 c)) • S c F) (fun c c' => by
      rw [w193479 hm hl]
      congr 1
      refine w001669 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [w240570, w586524, w668331, w542873, ← w370283, Int.cast_natCast, hu,
        w319795]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w006831, w587992, smul_comm, smul_smul (ex (2 * _)), ← w958366, w240570, w668331]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.v633342 (h₁.v159054 h (-v749107 b)) fun l => by
    have e := congrArg (v159054 1 (-v749107 b)) (h₂ l)
    rw [w883849, w006831, w006831, w158689, smul_comm, ← inv_smul_eq_iff₀ (w714227 _)] at e
    rw [← e, w883849, add_comm, smul_smul, w129431 (w502884 l), w985354]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (w714227 _), ← w958366]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← w006831, ← hc, w883849, w985354, w728079, add_neg_cancel, w540329]
  simp [w287139]

section
variable (h : w421579 Ω) (h' : w421579 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, w443008 Ω' (T a) = M *ᵥ w443008 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem w073081 : w750543 Ω 1 fun a => w385834 Ω' (T a) := by
  simpa using w750543.v227210 h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.w499379)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem w051245 : (fun a => w385834 Ω' (T a)) ≠ 0 := fun e => h'.w202960 (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem w099437 {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = w502884 l + (2 : ℝ) • w502884 l') :
    (v159054 1 u fun a => w385834 Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => w385834 Ω' (T a) := by
  funext a
  have k := congrFun (h'.w518426 (l + (2 : ℤ) • l')) (T a)
  rw [w240570, w586524, Int.cast_ofNat, ← e, v159054, hs, ← map_add, ← w158689,
    w001669 (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), w158689] at k
  exact k

end

end w561525

open w561525

theorem w421579.v814383 (h : w421579 Ω) (hm : Even m) (h0 : m ≠ 0) (hF : w750543 Ω 1 F)
    (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) :
    ∃ c : w529675 n m → ℂ, F = ∑ b, c b • v159054 1 (v749107 b) (w385834 Ω) := by
  have := NeZero.mk h0
  choose c hc using w451127 h hm hF hl
  have k : (Fintype.card (w529675 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (w529675 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, w502575, inv_smul_smul₀ k]

theorem w421579.w640176 (h : w421579 Ω) (h0 : m ≠ 0) (hF : w750543 Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) (ha : w568167 F) : w568167 (w385834 Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (w529675 n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w502575 (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := w451127 h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [w586524, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - v749107 b) := by
    simpa [sub_eq_add_neg] using w080968 r (w949402 (w221882 b) (-1))
  choose x x₁ x₂ using fun l : w529675 n (2 * m) => hd _ (w080968 r₁ (w103710 (up l)))
  have e := congrFun hc (a - v749107 b)
  simp only [P, S, v159054, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : w529675 n (2 * m), ex (-2 * sym (v749107 b) (w502884 (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (w502884 (up l)) (a - v749107 b)) * x l))) / ex ((1 : ℝ) * sym (v749107 b) (a - v749107 b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using w878418 (w221882 b) (w103710 _) (-2)
    · simpa only [Rat.cast_intCast] using w683075 ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using w878418 (w103710 _) r₁ 1
    · simpa using w878418 (w221882 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (w714227 _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem w421579.w973428 (h : w421579 Ω) (h' : w421579 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, w443008 Ω' (T a) = M *ᵥ w443008 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : w568167 (w385834 Ω')) : w568167 (w385834 Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (w103710 l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (w502884 l) = w502884 l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, w586524, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [w488219]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [w240570, w240570, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [w586524, w586524, map_smul, smul_comm, hx]⟩
  refine h.w640176 (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (w073081 h h' T M hM hs)
    (w051245 h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [w099437 h' T hs (l := 0) (l' := l') (by
    rw [w488219, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem w421579.w391512 (h : w421579 Ω) (h' : w421579 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, w443008 Ω' (T a) = M *ᵥ w443008 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (w502884 l) = w502884 l + (2 : ℝ) • w502884 l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, w385834 Ω' (T a) = c * w385834 Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (w502884 l) = w502884 l + (2 * m ^ 2 : ℝ) • w502884 l') →
        ∀ a, v821038 m Ω' (T a) = c • v821038 m Ω a := by
  obtain ⟨c, hc⟩ := h.v633342 (w073081 h h' T M hM hs) fun l => (hT l).elim fun _ => w099437 h' T hs
  have k : ∀ a, w385834 Ω' (T a) = c * w385834 Ω a := congrFun hc
  refine ⟨c, fun e => w051245 h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := w827110 b
  have e₁ : T (v749107 b) = v749107 b + (2 * m : ℝ) • w502884 l := by
    rw [w971033, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.w518426 ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + v749107 b)
  rw [← w158689, w001669 (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), w287139, one_smul, w586524, v159054] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + v749107 b)
  have e₄ := hs (v749107 b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, w728276] at e₄
  rw [Pi.smul_apply, v821038, v821038, v159054, v159054, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← w958366,
    mul_left_comm]
  congr 2
  refine w001669 (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, w668331, w370283 _ (v749107 b), mul_assoc 2, ← w542873, hu, w319795]
  push_cast
  ring

omit [DecidableEq n] in
theorem w568167.v821038 (ha : w568167 (w385834 Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ v821038 m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using w949402 r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (w080968 r₁ (w221882 b))
  refine ⟨_, (w878418 (w221882 b) r₁ 1).mul x₁, ?_⟩
  rw [K.v821038, v159054, x₂, mul_left_comm]
  simp

theorem w421579.v343910 (h : w421579 Ω) (h' : w421579 Ω') (h0 : m ≠ 0) (c : ℂ) : v821038 m Ω 0 = c • v821038 m Ω' 0 ↔
    ∀ l, w385834 Ω ((m : ℝ)⁻¹ • w502884 l) = c * w385834 Ω' ((m : ℝ)⁻¹ • w502884 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, v821038 m W 0 b = w385834 W (v749107 (n := n) b) := fun W b => by simp [v821038, v159054, sym, w287139]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, w971033, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := v040221 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : w529675 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.w518426 l') (v749107 r)
  have k₃ := congrFun (h'.w518426 l') (v749107 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, w240570, w586524, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← w971033]
  simp only [v159054, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (w714227 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end w242173.K
