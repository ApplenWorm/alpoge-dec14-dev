import P.M40905
import P.M94991
import P.M99484
import P.M12715
import P.M36237
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.V
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134
open W (w093127 w039537 v699051 w748115 w921278 w739545 w467740 w409063 w225675 w997872 w056596 w770704)
open w964983 (v930430 v376252 w731612 w379299)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l : w427199 D.n ℚ} {x y z : w295602 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : w295602 D.n ℝ → ℂ}

theorem w484330 : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y := by
  simp only [w380327, w926680.v974137, w372331, mul_one, one_mul, forall_const]; rfl
theorem v905798 (h : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := (((w229411 D 3).1 γ).1 h).1
theorem w174531 (h : γ ∈ D.w499190 3) : D.v463352 D (w277309 γ) := (w229411 D 3).2 γ (v905798 h)
theorem w590317 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w039537 (w277309 γ) y = v089970 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w418333 (γ δ : w473129 D.n) : w277309 (γ * δ) = w277309 γ * w277309 δ := w283727 γ δ
theorem w745033 (γ : w473129 D.n) : w277309 γ * w277309 γ⁻¹ = 1 ∧ w277309 γ⁻¹ * w277309 γ = 1 := w619373 γ
theorem w528135 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : w295602 c ℝ) : w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec y _ _).symm
theorem w191001 (cn : w731612) (h : γ ∈ D.w499190 3) (m : y ∈ D.X) (e : g (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y) :
    w225675 D k g (v089970 γ y) = w225675 D k f y := by
  rw [w225675, w225675, e, ← (w733844 cn (v905798 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem w403806 (w924829 : F.w311857) (D : w063846) : D.w346320 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => w889875 : D.v460018 ⊤ D.y₀ = D.X) ▸
  (w924829 D ⊤ _ ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩).2.2.2.2.2.2.2.1
theorem w425014 (a : D.v463352 D l) : w379299 D (w093127 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (v258651 a).e), (v258651 a).h⟩, a.2.2.2⟩
theorem w665867 (e : l * l = 1) : w093127 l * w093127 l = 1 := (w932100 l l).symm.trans ((congrArg w093127 e).trans w424650)
theorem w610732 (h : γ ∈ D.w499190 3) (y v : w295602 D.n ℝ) : w770535 D (v089970 γ y) (v089970 γ v) = w770535 D y v := by
  rw [← w590317, ← w590317]; exact (v258651 (w174531 h)).w770535 (m := D.mem) (m' := D.mem) y v
theorem w268179 (h : γ ∈ D.w499190 3) (y x : w295602 D.n ℝ) : v974390 D (v089970 γ y) (v089970 γ x) = v974390 D y x := by
  rw [v974390, v974390, ← w610732 h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem w367788 (h : γ ∈ D.w499190 3) (m : w739545 D B y) : w739545 D B (v089970 γ y) := by
  simpa only [one_pow, mul_one, w590317] using
    w561233 (w174531 h) ((congrArg (w921278 1) (inv_eq_right_inv (w745033 γ).1)).mpr (w328507 γ⁻¹.1)) m
theorem w676366 {l' : w427199 D.n ℚ} (h : γ ∈ D.w499190 3) (e : w277309 γ * l = l' * w277309 γ) (m : y ∈ w409063 D (w093127 l)) : v089970 γ y ∈ w409063 D (w093127 l') :=
  ⟨w893910 (v905798 h) m.1, by
    change w039537 _ _ = _
    rw [← w590317, ← w528135, ← e, w528135, show w039537 l y = y from m.2]⟩
theorem w989168 {l' : w427199 D.n ℚ} (e : l' * w277309 γ = w277309 γ * l) : w277309 γ⁻¹ * l' = l * w277309 γ⁻¹ := by
  rw [← mul_one l', ← (w745033 γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (w745033 γ).2, one_mul]
theorem w441847 (D : w063846) : w816164 D (D.w499190 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem w652212 {r : ℝ} (m : y ∈ D.X) : w056596 D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem w885135 (h : w056596 D (1 / B) x y) (w744651 : 0 < T) (le : T ≤ B) : w056596 D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem w290344 (h : w056596 D (1 / B) x y) : 1 + √(v974390 D y x) ≤ 2 := by
  have : √(v974390 D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem w184853 (h : w380327 D Γ l k f) (c : ℂ) : w380327 D Γ l k (c • f) := ⟨w690656 h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem w370546 (L : Γ ≤ D.w499190 3) (hu : w380327 D (D.w499190 3) 1 k₀ u) (h : w380327 D Γ l k f) : w380327 D Γ l (k₀ + k) (u * f) :=
  ⟨w671595 (w695950 hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, w492203 hu (L m) p.1]; ring⟩
theorem w578968 {C : ℝ} (C0 : 0 < C) (y : w295602 D.n ℝ) : w225675 D k (((C⁻¹ : ℝ) : ℂ) • f) y = w225675 D k f y / C := by
  rw [w499866, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem w755921 : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (w371462 1).trans (by norm_num)
theorem v370353 {C : ℝ} {S : Set (w295602 D.n ℝ)} (h : IsLUB (w225675 D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, w225675 D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < w225675 D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [w578968 C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : w181703) (m : z ∈ D.X) (M : w427199 D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + w770535 D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, w770535 D z ((M * (w825663 D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (w842308 m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (w825663 D.L ℝ)⁻¹) i) w).2
  have e : (M * (w825663 D.L ℝ)⁻¹) i ⬝ᵥ w825663 D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (w825663 D.L ℝ)⁻¹) *ᵥ w825663 D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (w084195 (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => w770535 D z ((M * (w825663 D.L ℝ)⁻¹) i)) (fun i _ => w842308 m _) (Finset.mem_univ i)).trans hA
  have a := w842308 m ((M * (w825663 D.L ℝ)⁻¹) i)
  have b := w842308 m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (w770535 D z w), mul_nonneg (a.trans q) b]
theorem w972652 (cn : w731612) (w595371 : w738794) (nm : w181703) (w377640 : w335350) (w361913 : w008321) (s : v699051 D) (L : w816164 D Γ Y) (i : D.v463352 D l) (d : w921278 B l)
    (h : w380327 D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ w409063 D (w093127 l), w739545 D Z y → w225675 D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := w377640 D.n, w361913 D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(w825663 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : w427199 D.n ℚ × w295602 D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * w277309 γ = w277309 γ * l → ∃ δ ∈ Γ, w277309 δ * l = l * w277309 δ ∧
      ∀ y, ‖v089970 δ y‖ ≤ A + w770535 D p.2 (v089970 γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * w277309 γ = w277309 γ * l
    · obtain ⟨m, γ₀, w586492, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem w586492) g, by
        rw [w418333, mul_assoc, ← e, ← mul_assoc, w989168 e0, mul_assoc], fun y => by rw [w964983.P.w963817]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : w497977 fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, w223984, y2, w501625⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, w042049⟩ := hS l y₁ i (w278755 d (by omega)) w223984.2 (w526998 y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p w042049.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := w676366 (L.1 g') e m
  have n1 := (h3 D le_rfl _ w042049.1 _ (w893910 (v905798 (L.1 g)) w223984.1)).2.2.2.1 (v089970 γ y)
  obtain ⟨-, -, -, w570428, -, -, w074350, -⟩ := h3 D le_rfl _ w223984.1 _ m.1
  have w809400 : √(v974390 D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((w595371 D y m.1).2.2.1 y₁ w223984.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (w501625 Z t).trans (by nlinarith)⟩
  have w888237 : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [w610732 (L.1 g)] at n1
  rw [← w191001 cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add w888237 (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (w290344 w042049) _) ((w570428 y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl w809400) _)
      w074350 (w842308 m.1 y) (by positivity))) (w842308 w223984.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem w236842 (cn : w731612) (w595371 : w738794) (nm : w181703) (w377640 : w335350) (w361913 : w008321) (dec : w024916) (s : v699051 D) (L : w816164 D Γ Y) (i : D.v463352 D l)
    (d : w921278 B l) (h : w380327 D Γ l k f) (w450000 : 0 < k₀) (hu : w380327 D (D.w499190 3) 1 k₀ u) (b : ∀ y ∈ D.X, w225675 D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := w972652 cn w595371 nm w377640 w361913 s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(w825663 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : w497977 fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (w441847 D) (w478177 D) (mul_one 1) w218927 w450000 hu (fun y m => b y m.1) y
    (w372331.2 m.1)
  have q : ∀ κ : ℕ, w739545 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → w225675 D k₀ u y ≤ Real.exp (1 - κ) →
      w225675 D k₀ u y * w225675 D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (w801086 _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [w387677]
  by_cases e : ∃ κ : ℕ, w739545 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : w225675 D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (w801086 _ _ _ _)).trans (by positivity)

theorem v918387 {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem w362796 (y : w295602 D.n ℝ) : ‖f y * (√(v376252 D y ^ k) : ℝ)‖ = w225675 D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), w225675]
def w044606 : Prop := w139441 fun c D X => ∀ (Z k : ℕ) (s : Finset (w295602 D.n ℝ)), (∀ y ∈ s, w739545 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  w380327 D (D.w499190 3) 1 k u ∧ (∀ x ∈ D.X, w225675 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * w225675 D k u y
theorem w917848 (w794211 : w642604) : w044606 := fun n => by
  obtain ⟨c, hc⟩ := w794211 n
  obtain ⟨a, ha⟩ : w497977 fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have w475049 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, w380327 D (D.w499190 3) 1 k u ∧ (∀ x ∈ D.X, w225675 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ w225675 D k u y := fun y => by
    obtain ⟨u, u1, w780697, w991243⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, w484330.2 u1, w780697, ?_⟩
    have p := w991243 y (w652212 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.w825404 (w964983.w595371 D y) y ^ k / (√(v376252 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.w825404 (w964983.w595371 D y) y‖ = v376252 D y from rfl, Real.div_sqrt] at q
    unfold w225675
    linarith
  choose u u1 w780697 w991243 using this
  obtain ⟨b, hb⟩ := v918387 (fun q p : S => u q p * (√(v376252 D p ^ k) : ℝ)) fun p => (w991243 p).trans_eq (w362796 _).symm
  have e : ∀ x, w225675 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(v376252 D x ^ k) : ℝ))‖ := fun x => by
    rw [← w362796, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, w184853 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (w380327 D (D.w499190 3) 1 k) (fun _ _ => w239409)
    w263818 (s := Finset.univ) fun q _ => w184853 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [w578968 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, w362796, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (w780697 q x m) (w801086 _ _ _ _) (Nat.cast_nonneg _)
  · rw [w578968 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem w385314 {c : ℝ} (h : 1 ≤ c * w225675 D k f y) : f y ≠ 0 := fun e => by
  rw [w225675, e, norm_zero, zero_mul, mul_zero] at h; linarith
def w940528 : Prop := w139441 fun c D X => ∀ Γ Y k v, w816164 D Γ Y → w534867 D Γ k v → ∃ y, w739545 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  w056596 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → w056596 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem w976620 (cn : w731612) (w924829 : F.w311857) (w595371 : w738794) (nm : w181703) (w377640 : w335350) (w361913 : w008321) (dec : w024916) (w994276 : w770704) (w794211 : w642604) : w940528 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := w377640 n, w917848 w794211 n, dec n, w994276 n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (w478177 D) w218927 (w372331.2 w350410)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, w780697, w991243⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have w450000 : 0 < k₀ := by rw [e]; positivity
  have w744651 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := w236842 cn w595371 nm w377640 w361913 dec s L (w478177 D) w218927 v1 w450000 u1 w780697
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (w372331.2 m)).image (w225675 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (w403806 w924829 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, w372331.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => w385314 (w991243 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, w617143, w020316⟩ := v370353 hC C0
  have g := w184853 (w370546 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have w456816 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (w478177 D) (mul_one 1) w218927 (by omega) g g1 z w617143
    n).trans w755921).not_gt w020316
  refine ⟨z, w526998 w456816 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (w425014 (w478177 D)) (w665867 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (w372331.2 (And.left a)) y (w372331.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : w225675 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [w225675, o]
  linarith [(w x z a w617143.1).1, (w x' x b a.1).1]
theorem w963654 (w504903 : w940528) (w292208 : w797037) : w117873 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := w504903 n, w292208 n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', w087246, w105579, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨w478177 D,
    w278755 w218927 (Nat.one_le_pow _ _ (by omega)), (w372331.2 t.1).2⟩) t
  exact p x x' (w652212 t.1) w105579 (z _ (w871686 w087246 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def w472343 : Prop := w189009 fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → w739545 D T y → ∃ α, w300119 D ((X + T + 2) ^ c) α ∧ w056596 D (1 / T) (w039537 α y₀) y
theorem w305471 (gp : v508713) (nm : w181703) (w552296 : w158966) : w472343 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := w552296 D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y w744651 w456816 => ?_⟩
  have m := b.2.2.2.1 _ C.w996675.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y w456816.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ w526998 w456816 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, w278755 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem w337926 (w504903 : w940528) (w962180 : w472343) : w799556 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := w504903 n, w962180 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, w456816, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) w456816
  exact ⟨α, ⟨a.1, a.2.1, w278755 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (w652212 w456816.1) q⟩
theorem w345994 (w504903 : w940528) (w962180 : w472343) (w292208 : w797037) (w261767 : w040726) : w176990 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, w319233, h5⟩ := w504903 n, w962180 D₀ y₀ t₀ C n, w292208 n, w261767 D₀ y₀ t₀ C n, w099518 n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ w319233)) ^ c₃ := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, w456816, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) w456816
  obtain ⟨-, w450000, -, w456038⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, w456038, -, w475049⟩ := w456038 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have w468464 : X + 2 ≤ X + Y + k + 2 := by omega
  have w744651 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := w278755 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (w439204 a.1), mul_one]
  obtain ⟨w674330, -, w399631⟩ := w475049 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) w319233
  obtain ⟨x', w087246, w105579, w358612⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ w319233) (fun _ => α * t 0 * α⁻¹)
    (w039537 α (w039537 ι y₀)) (by omega) (fun _ => ⟨w674330, w278755 w399631 (by omega), by rw [← w528135 _ α, e, w528135, w456038]⟩)
    (w526998 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (w526998 w450000 (Nat.pow_le_pow_left w468464 _))) (by omega))
  exact p _ x' q (w885135 w105579 w744651 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, w278755 a' (by omega)⟩, e⟩ (w358612 0)
    (w871686 w087246 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : w731612) (w924829 : F.w311857) (w595371 : w738794) (nm : w181703) (w377640 : w335350) (w361913 : w008321) (dec : w024916) (w994276 : w770704) (w794211 : w642604)
include cn w924829 w595371 nm w377640 w361913 dec w994276 w794211
theorem w014472 (w292208 : w797037) : w117873 := w963654 (w976620 cn w924829 w595371 nm w377640 w361913 dec w994276 w794211) w292208
theorem w881212 (gp : v508713) (w552296 : w158966) : w799556 := w337926 (w976620 cn w924829 w595371 nm w377640 w361913 dec w994276 w794211) (w305471 gp nm w552296)
theorem w392160 (gp : v508713) (w552296 : w158966) (w292208 : w797037) (w261767 : w040726) : w176990 := w345994 (w976620 cn w924829 w595371 nm w377640 w361913 dec w994276 w794211) (w305471 gp nm w552296) w292208 w261767
end
end w581521.w569026.V
