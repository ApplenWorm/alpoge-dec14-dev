import P.M83538
import P.M79296
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.K
open Matrix w063846 Filter
open L (w283727 w619373 w533388)
open w692049 (v080436 Eqv w277309 w962158)
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {p d d' M n : ℕ} {α β : w427199 D.n ℚ} {a b k : w427199 D.n (w119390 p)} {q : w661628 p}
theorem w912447 {α : w427199 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, w277309 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem w991203 : w940399 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, w277309 A = (d : ℚ) • α) ∧
    ∃ A, w277309 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨w912447.2 h4 i j, w912447.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, w912447.1 fun i j => (h4 i j).1, w912447.1 fun i j => (h4 j i).2⟩
theorem w518282 (h : w940399 D D d α) : α * α⁻¹ = 1 := (w991203.1 h).2.1
theorem w840396 (h : w940399 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (w518282 h)
theorem w991288 (h : w940399 D D d α) : w940399 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w991203.1 h
  exact ⟨h0, h3, _, h2, h1, w840396 h, fun i j => ⟨w912447.2 h5 i j, w912447.2 h4 j i⟩⟩
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := w991203.1 h
  obtain ⟨w586492, g1, g2, w731638, ⟨A', w969539⟩, B', w120277⟩ := w991203.1 h'
  rw [w991203, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 w586492, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], w110854 h2 g2, w110854 w731638 h3,
    ⟨A * A', by rw [w418333, h4, w969539, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [w418333, h5, w120277, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem w089934 (h : 0 < d) : w940399 D D d 1 := ⟨h, w616951, 1, w616951, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem w257436 {γ : w473129 D.n} : γ ∈ D.w499190 M ↔ w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1 := (L.w229411 D M).1 γ
theorem w697218 (γ δ : w473129 n) : w430843 (γ * δ) = w430843 γ * w430843 δ := w283727 γ δ
theorem w002485 (γ : w473129 n) : (w430843 γ)⁻¹ = w430843 γ⁻¹ := inv_eq_right_inv (w619373 γ).1
theorem w149260 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v159054 (w430843 γ) y = v089970 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w743427 (γ : w473129 n) : v083616 (w430843 γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w728465 (α β : w427199 n ℚ) : v083616 (α * β) = v083616 α * v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem w316940 {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w940399 D D 1 (w430843 γ) := by
  have k : ∀ γ ∈ D.w499190 M, D.Hom D (w430843 γ) := fun γ h => ((L.w229411 D M).2 γ (w257436.1 h).1).2.2
  rw [w991203, w002485, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (w619373 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem w912113 {M' : ℕ} (h : M ∣ M') : D.w499190 M' ≤ D.w499190 M := fun _ u =>
  w257436.2 ⟨(w257436.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((w257436.1 u).2 i j)⟩
theorem w096662 : Function.Injective (w277309 : w427199 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem w086039 : w277309 (1 : w427199 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem w329596 (h : w940399 D D d α) {A B : w427199 D.n ℤ} (e : w277309 A = α) (e' : w277309 B = α⁻¹) : ∃ γ, w323984 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 h
  have i : A * B = 1 := w096662 (by rw [w418333, e, e', h1, w086039])
  let γ : w473129 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, v089970 γ y = v159054 α y := fun y => e ▸ (w149260 γ y).symm
  have z : ∀ x, w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := fun x => by
    ext i j; simp [w277309, ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => w096662 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((w354353 _ _ y).symm.trans (by rw [h1, w221738]))⟩⟩, rfl⟩
  rw [w418333, w418333, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem w994164 (h : w940399 D D d α) {δ : w473129 D.n} (u : δ ∈ D.w499190 (M * d ^ 2)) : ∃ γ ∈ D.w499190 M, w430843 γ = α⁻¹ * w430843 δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := w991203.1 h
  have k : ∀ δ ∈ D.w499190 (M * d ^ 2), ∃ Z : w427199 D.n ℤ, w277309 (1 + (M : ℤ) • Z) = α⁻¹ * w430843 δ * α := fun δ u => by
    choose Z w512847 using (w257436.1 u).2
    have e : w430843 δ = 1 + ((M : ℚ) * d ^ 2) • w277309 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
      rw [← w086039]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, w430843, w277309, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, w840396 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (w277309 B * w277309 (of Z) * w277309 A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := w329596 (w138600 (w138600 (w991288 h) (w316940 u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, w002485, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, w257436.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg w277309 g2).trans e⟩
theorem w735497 (h : w940399 D D d α) : w342685 p α * w342685 p α⁻¹ = 1 := by rw [← w439922, w518282 h, w410623]
theorem w753809 (h : w940399 D D d α) : w342685 p α⁻¹ * w342685 p α = 1 := mul_eq_one_comm.1 (w735497 h)
theorem w803080 (h : w940399 D D d α) : (w342685 p α)⁻¹ = w342685 p α⁻¹ := inv_eq_right_inv (w735497 h)
theorem w252948 (q : w661628 p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem w228848 (h : w940399 D D d α) : w153377 q ‖(d : ℚ_[q.1.1])‖⁻¹ (w342685 p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := w991203.1 h
  have := w688415 (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (w252948 q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem w396064 : w929197 1 a 0 ↔ ∀ q, w153377 q 1 a := by simp only [w206640, sub_zero, Nat.cast_one, norm_one]
theorem w291191 {a' b' : w427199 D.n (w119390 p)} {r : ℝ} (h : w153377 q r (a - b)) (w575353 : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : w153377 q 1 a') (i' : w153377 q 1 b') : w153377 q r (a' - b') := by
  have := (i.mul h.symm one_pos.le w575353).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem w977139 {γ : w473129 D.n} (h : γ ∈ D.w499190 M) (hp : p.Prime) : w929197 M (w342685 p (w430843 γ)) 1 := by
  choose Z w512847 using (w257436.1 h).2
  rw [← w410623, ← w086039]
  exact w480588 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, w430843, w277309, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem w073250 (hp : p.Prime) (q : w661628 p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem v054060 (hp : p.Prime) (u : ℕ → w427199 n (w119390 p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → w929197 M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → w929197 M (u M) a := by
  have k : ∀ i j (q : w661628 p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (w073250 hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (w252948 q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (w073250 hp q m)
    exact (w206640.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((w206640.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem v804236 (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : w661628 p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, w951349 hp, one_pow, one_mul]⟩

variable (D p) in
def w056596 : Set (w427199 D.n (w119390 p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.w499190 3, w929197 M (w342685 p (w430843 γ)) k}
theorem w719297 (γ : w473129 n) : w153377 q 1 (w342685 p (w430843 γ)) := w688415 γ.1
theorem w866055 (h : k ∈ w056596 D p) : w153377 q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (w206640.1 e q).symm.w471698 (w968726 q 1) (w719297 γ)
theorem w859955 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) : w342685 p (w430843 γ) ∈ w056596 D p := fun _ _ _ =>
  ⟨γ, h, w206640.2 fun _ => w238908 (norm_nonneg _)⟩
theorem w290344 : 1 ∈ w056596 D p := by simpa only [show w430843 (1 : w473129 D.n) = 1 from w533388, w410623] using w859955 (p := p) (D.w499190 3).one_mem
theorem w261163 (h : a ∈ w056596 D p) (h' : b ∈ w056596 D p) : a * b ∈ w056596 D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, w206640.2 fun q => by
    rw [w697218, w439922]; exact (w206640.1 e q).w040872 (w206640.1 e' q) (norm_nonneg _) (w719297 γ) (w866055 h')⟩
theorem w676386 (h : k ∈ w056596 D p) : k ∈ w234091 D p := ⟨1, 1, k, w150567, by rw [w410623, one_mul], h⟩
theorem w803180 (h : w940399 D D d α) : w342685 p α ∈ w234091 D p := ⟨d, α, 1, h, (mul_one _).symm, w290344⟩
variable [Fact p.Prime]
theorem v387606 : p.Prime := Fact.out
theorem w682751 (h : w940399 D D d α) (u : k ∈ w056596 D p) : ∃ γ ∈ D.w499190 3, ∃ k' ∈ w056596 D p, k * w342685 p α = w342685 p (w430843 γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.w499190 3, f γ.1 = r ∧ w929197 M (w342685 p (w430843 γ)) k := by
    by_contra! z
    choose m m0 w871141 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => w871141 r)
    exact z _ γ v rfl (w206640.2 fun q => (w206640.1 e q).mono (w631263 q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, w685942, -, w807418⟩ := v804236 (p := p) v387606 h.1
  refine ⟨γ, v, w342685 p α⁻¹ * (w342685 p (w430843 γ⁻¹) * k) * w342685 p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← w439922, ← w439922, mul_assoc _ α, w518282 h, mul_one, ← w002485, w518282 (w316940 v), w410623,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (w685942.pow_left 2))
  obtain ⟨γ', v', g⟩ := w994164 h (M := 3) (δ := γ⁻¹ * δ) (w257436.2 ⟨(w257436.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', w206640.2 fun q => ?_⟩
  rw [g, w439922, w439922, w697218, w439922, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (w252948 q h.1).ne'
  exact (((w228848 (w991288 h)).mul ((w719297 γ⁻¹).mul (w206640.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (w228848 h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, w807418]; field_simp))
theorem w893178 (h : a ∈ w234091 D p) (h' : b ∈ w234091 D p) : a * b ∈ w234091 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := w682751 g1 h2
  exact ⟨_, _, _, w138600 h1 (w138600 (w316940 v) g1), by rw [mul_assoc, ← mul_assoc k, e, w439922 α, mul_assoc, mul_assoc], w261163 w g2⟩
theorem w367226 (h : k ∈ w784683 D p M) : w153377 q 1 k := (w206640.1 h.2.1 q).w471698 (w968726 q M) w701782
theorem w932978 : 1 ∈ w784683 D p M := ⟨w676386 w290344, w206640.2 fun _ => w238908 (norm_nonneg _), w396064.2 fun _ => by
  rw [_root_.inv_one]; exact w701782⟩
theorem w459576 (h : a ∈ w784683 D p M) (h' : b ∈ w784683 D p M) : a * b ∈ w784683 D p M :=
  ⟨w893178 h.1 h'.1, w206640.2 fun q => by
    simpa only [mul_one] using (w206640.1 h.2.1 q).w040872 (w206640.1 h'.2.1 q) (norm_nonneg _) (w367226 h) w701782,
    w396064.2 fun q => by rw [Matrix.mul_inv_rev]; exact (w396064.1 h'.2.2 q).w078504 (w396064.1 h.2.2 q)⟩
theorem w295128 {j : ℕ} (h : w940399 D D (p ^ j) β) (e : w933418.Eqv p 3 β 1) : w342685 p β ∈ w784683 D p 3 :=
  ⟨w803180 h, by rw [← w410623]; exact w480588 v387606 e, w396064.2 fun q => by
    rw [w803080 h]; exact (w228848 (w991288 h)).mono (by rw [Nat.cast_pow, norm_pow, w951349 v387606, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem w915672 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three v387606).2 h3.ne
theorem w625660 (h : k ∈ w056596 D p) : ∃ k' ∈ w056596 D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : w473129 D.n, w342685 p (w430843 γ) * w342685 p (w430843 γ⁻¹) = 1 := fun γ => by
    rw [← w439922, show w430843 γ * w430843 γ⁻¹ = 1 from (w619373 γ).1, w410623]
  obtain ⟨k', e'⟩ := v054060 v387606 (fun M => w342685 p (w430843 (γ M)⁻¹)) fun M M' m c l => w206640.2 fun q =>
    w291191 ((w206640.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((w206640.1 (e M' m c) q).symm.mono
      (w631263 q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (w719297 _) (w719297 _)
  have w : k' ∈ w056596 D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (w773678 v387606 h3 fun M l => w206640.2 fun q => i (γ M) ▸ (w206640.1 (e M l.1 l.2.2) q).w040872
    (w206640.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (w719297 _) (w866055 w)).symm⟩
theorem w558873 (h : k ∈ w056596 D p) : k ∈ w784683 D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (w915672 h3); let ⟨_, w, i⟩ := w625660 h3 h
  ⟨w676386 h, w206640.2 fun q => (w206640.1 e q).symm.trans (w206640.1 (w977139 u v387606) q), w396064.2 fun _ => inv_eq_right_inv i ▸ w866055 w⟩
theorem w690378 (h : a ∈ w234091 D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ w234091 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := w625660 h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, w803080 h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, w735497 h1], w893178 (w676386 w) (w803180 (w991288 h1))⟩
theorem w282462 (h : a ∈ w234091 D p) : a * a⁻¹ = 1 := (w690378 h3 h).1
theorem w994853 (h : a ∈ w234091 D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (w282462 h3 h)
theorem w520097 (h : k ∈ w784683 D p M) : k⁻¹ ∈ w784683 D p M :=
  ⟨(w690378 h3 h.1).2, w206640.2 fun q => w291191 (w206640.1 h.2.1 q) (norm_nonneg _) (w994853 h3 h.1) (mul_one 1) (w396064.1 h.2.2 q) w701782,
    w396064.2 fun _ => (inv_eq_left_inv (w282462 h3 h.1)).symm ▸ w367226 h⟩
theorem w086941 (v : w149144 D p) (h : a ∈ w234091 D p) : ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ w342685 p α * a ∈ w784683 D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, w731638, rfl⟩ := v d α h1
  exact ⟨d', _, c, w991288 g1, by
    rw [w439922, ← mul_assoc, ← mul_assoc, w753809 g1, one_mul]; exact w459576 (w295128 g2 w731638) (w558873 h3 h2)⟩
omit h3 in
theorem w728312 (h : w940399 D D d α) (c : d.Coprime p) (m : 0 < M) (w871141 : M.Coprime p) (u : w342685 p α ∈ w784683 D p M) :
    ∃ γ ∈ D.w499190 M, α = w430843 γ := by
  have k : ∀ α : w427199 D.n ℚ, (∃ A, w277309 A = (d : ℚ) • α) → (∀ q, w153377 q 1 (w342685 p α)) → ∃ A, w277309 A = α := fun α e i => by
    have := w912447 (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact w454609 (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := w991203.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => w367226 u
  obtain ⟨B, e'⟩ := k _ h5 fun q => w803080 (p := p) h ▸ w396064.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := w329596 h e e'
  exact ⟨γ, w257436.2 ⟨g, w151568 m w871141 (by rw [e, w086039, w410623]; exact u.2.1)⟩, e.symm⟩

end w581521.w380013.K
