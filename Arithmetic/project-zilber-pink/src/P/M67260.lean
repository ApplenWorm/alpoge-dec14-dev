import P.M52712
import P.M92062
import P.M94854
import P.M69088

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open w692049 (v080436 Eqv w277309 w962158)
variable {p n m N N' M : ℕ} {a b : w427199 n (w119390 p)} {q : w661628 p} {r : ℝ}

theorem v506644 (h : m ≠ 0) : ∀ x : w119390 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : w661628 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : w119390 p) (q : w661628 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : w661628 p => K.w252948 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, w223984⟩ : ∃ y : w119390 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : w661628 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : w661628 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, w223984 q⟩ : ℤ_[q.1.1]) (K.w252948 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (w223984 q)).trans_eq (w951349 hl ⟨q.1, c⟩).symm]
theorem w023898 (h : m ≠ 0) (u : w929197 1 a 0) : ∃ A : w427199 n ℤ, w929197 m (w342685 p (w277309 A)) a := by
  choose z hz using fun i j => v506644 h (a i j) fun q => w061686.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem w014140 (hp : p.Prime) {A B : w427199 n ℤ} (h : w217210 M A B) : w929197 M (w342685 p (w277309 A)) (w342685 p (w277309 B)) := by
  choose Z w512847 using h
  refine w480588 hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [w277309] using congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
theorem w783424 (h : 0 < N) : w153377 q (‖(N : ℚ_[q.1.1])‖ * r) ((N : w119390 p) • a) ↔ w153377 q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.w252948 q h))
theorem w486274 (e : a = b) (h : w153377 q r b) : w153377 q r a := e ▸ h
theorem w683508 (h : w541669 N a) (h' : w541669 N' b) : w541669 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  w061686.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 h.2.2.1 q).w078504 (w061686.1 h'.2.2.1 q),
  w061686.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 h'.2.2.2 q).w078504 (w061686.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (w427199 n (w119390 p))ˣ
def w015127 (N : ℕ) (u : U n p) : Prop := w541669 N u.1
variable {g u x y : U n p}
theorem v779951 : w015127 N u ↔ 0 < N ∧ ∀ q, w153377 q 1 ((N : w119390 p) • u.1) ∧ w153377 q 1 ((N : w119390 p) • u⁻¹.1) := by
  simp only [w015127, w541669, w061686, u.isUnit, true_and, coe_units_inv, forall_and]
theorem w433190 : w015127 1 u ↔ ∀ q, w153377 q 1 u.1 ∧ w153377 q 1 u⁻¹.1 := by simp only [v779951, one_pos, true_and, Nat.cast_one, one_smul]
theorem w015127.mul (h : w015127 N x) (h' : w015127 N' y) : w015127 (N * N') (x * y) := w683508 h h'
theorem w015127.v308409 (h : w015127 N x) : w015127 N x⁻¹ := v779951.2 ⟨h.1, fun q => ((v779951.1 h).2 q).symm⟩
theorem w015127.v376620 (h : w015127 N x) (e : x = y) (e' : N = N' := by ring) : w015127 N' y := e ▸ e' ▸ h
variable (p) in
def w705934 : (w427199 n ℚ)ˣ →* U n p := Units.map (w626589 p).mapMatrix.toMonoidHom
theorem w270846 {α : w427199 n ℚ} (h : ∃ A, w277309 A = (N : ℚ) • α) : w153377 q 1 ((N : w119390 p) • w342685 p α) :=
  let ⟨A, e⟩ := h; w556455 (p := p) N α ▸ e ▸ w688415 A
theorem w318890 {α : (w427199 n ℚ)ˣ} (h : w962158 N α.1) : w015127 N (w705934 p α) := let ⟨a, _, A, B, c, d⟩ := h
  v779951.2 ⟨a, fun _ => ⟨w270846 ⟨A, c⟩, w270846 (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem w962158.v791575 {α : w427199 n ℚ} (h : w962158 N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem w796991 (h : w015127 N g) (c : w153377 q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : w153377 q 1 (g⁻¹.1 * b * g.1)) : w153377 q 1 (g⁻¹.1 * a * g.1) := by
  refine w153377.w471698 ((w783424 (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((v779951.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((v779951.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem w017548 (h : w015127 N g) (c : w929197 (N ^ 2) x.1 1) (q) : w153377 q 1 (g⁻¹ * x * g).1 :=
  w796991 h (w206640.1 c q) (by rw [mul_one, g.inv_mul]; exact w701782)
theorem w972899 (h : w015127 N x) (c : ∀ q : w661628 p, w153377 q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : w119390 p) • y.1 - (N : w119390 p) • x.1)) :
    w929197 M (x⁻¹ * y).1 1 := w206640.2 fun q => (w783424 h.1).1 ((w783424 h.1).1 (by
  have := ((v779951.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, w015127 N (u ^ j)) (m0 : 0 < M) : ∃ m, w929197 M (u ^ (m + 1)).1 1 ∧ w929197 M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => w023898 (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((w206640.1 (hA _) q).symm.trans (w206640.1 (w014140 hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (w206640.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ w972899 (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ w972899 (h _) fun q => (this q).symm⟩
theorem w015127.pow (h : w015127 1 u) (j : ℕ) : w015127 1 (u ^ j) := w015127.v376620 (N := 1 ^ j) (x := u ^ j) (w541669.pow h j) rfl (one_pow j)
theorem v100079 {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem w880289 (hp : p.Prime) (h : w015127 N g) (h' : w015127 1 u) (c : ∀ q, w153377 q 1 (g⁻¹ * u * g).1) : w015127 1 (g⁻¹ * u * g) := w433190.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [v100079]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).w078504 (w017548 h e q)⟩

theorem w844361 (w644784 : w460388) (e : Loc p) (h2 : 2 < p) {z : w427199 n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : w427199 n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := w644784.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (w581521.w710869.w589363 e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.w285451 _).1 y.2)).ne this
theorem w048175 (grp : w993993) (red : w883958) (rat : w275580) (w644784 : w460388) : w766569 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, rat⟩ := rat D C g w996693
  refine ⟨c1 + c2 + w915672 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J w513829 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have w630743 := fun η η' => (r1 _ _ (w513829 η)).1 _ _ (w513829 η')
  have w367541 := fun η : S => (r1 _ _ (w513829 η)).2 (h η η.2).2.2.1
  have w030712 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (w513829 _)).1 _ _ (w630743 η η').1).2.1 rfl
  let φ : S →* w427199 e.s.N e.K := ⟨⟨J, by
    have := (w790433 e.hH.1 (w367541 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← w030712, one_mul]⟩, w030712⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, w061686.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (w206640.1 b q).w471698 (w968726 q 3) w701782⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => w476069.w740360 (e.v224196 (by omega)) (w367541 η).1
  obtain ⟨f, hf⟩ := e.v500975 e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := w844361 w644784 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (w367541 _).2.1 (w367541 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((w630743 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end w581521.w380013.w710869
