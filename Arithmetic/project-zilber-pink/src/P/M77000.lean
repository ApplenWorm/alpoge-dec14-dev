import P.M81238
import P.M96404
import P.M25579

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w695490
open Matrix w581521.E w581521.E.w590302 w581521.Z.v080436 w581521.L IsUltrametricDist
open w692049 (w277309 w962158 Eqv)
open W (w039537 v699051)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {M a b r j : ℕ} {ε : w427199 D.n ℚ_[l]} {α β : w427199 D.n ℚ} {y : w295602 D.n ℝ}

omit [Fact l.Prime] in
theorem w597550 (sp : w234091.w792789) (h : v699051 D) : w102596 D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [w605519, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((w934931 (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [w729349]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem v023688 : 0 < l := (Fact.out : l.Prime).pos
theorem v596482 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem w150855 {n : ℕ} {A : w427199 n ℚ} (h : A ∈ w935529 n) : ‖v083616 ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (w968726 zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : w427199 n ℚ} (h : w231743 (w447730 l) A) (c : ‖v083616 ℚ_[l] A‖ ≤ 1) : A ∈ w935529 n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := w269440 (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((w968726 zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (v023688 (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem w470235 {n : ℕ} (A : w427199 n ℚ) (k : ℤ) : ‖v083616 ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖v083616 ℚ_[l] A‖ := by
  rw [w315169, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem w954871 (k : ℤ) : (l : ℚ) ^ k ∈ w447730 l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(v023688 (l := l)).ne']⟩]
theorem w998394 (h : α ∈ w265173 D l M) : D.v463352 D α := h.2.1.elim fun _ d => w971319 d.2.1.isUnit h.1.1 h.1.2
theorem w492209 (h : α ∈ w265173 D l M) (h' : β ∈ w265173 D l M) : α * β ∈ w265173 D l M := by
  obtain ⟨γ, m, e⟩ := (v482476 l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (v083616 ℚ_[l]) α β).trans e)]
theorem w203602 (h : α ∈ w265173 D l M) : α⁻¹ ∈ w265173 D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (w933283 v023688).1 h
  refine (w933283 v023688).2 ⟨(w886663 (w998394 h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem w039603 (h : α ∈ w265173 D l M) : w962158 (l ^ j) α ↔ ‖v083616 ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖v083616 ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ w265173 D l M, (∃ A, w277309 A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖v083616 ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (w933283 v023688).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans v596482) j), ← zpow_natCast, ← _root_.zpow_neg, ← w470235, Nat.cast_pow, ← zpow_natCast]
    exact ⟨w150855, int (p.smul (w954871 _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (w203602 h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (w203602 h)).2 q; ⟨pow_pos v023688 _, (w823828 (w998394 h)).ne_zero, A, B, p, q⟩⟩
theorem w740284 (c : M.Coprime l) (h : α ∈ w265173 D l M) :
    ‖v083616 ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.w499190 (M * l ^ a), w430843 γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖v083616 ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖v083616 ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, w315169, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans v596482) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := w894007 (w751940 p); (k S (e ▸ t)).2 (w150855 s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (w933283 v023688).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(v023688 (l := l)).ne']
  exact w728312 (w998394 h) (int (s.smul (w954871 _)) ((k _ e).1 p)) e
theorem w002831 {n : ℕ} {c : ℝ} {g : w427199 n ℚ_[l]} (h : 0 ≤ c) : w732326 c g ↔ ‖g‖ ≤ c := (w968726 h).symm
theorem w067924 (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.w137743 D, α * ω = ω * α) : ε * v083616 ℚ_[l] α = v083616 ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * v083616 ℚ_[l] A).map φ = ε.map φ * A ∧ (v083616 ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, w600122, p]).symm).trans (u φ α).2.symm) i) j
theorem w177809 (p : v921748 D ε) : α ∈ w627390 D M ε ↔ α ∈ w265173 D l M ∧ ‖(1 - ε) * v083616 ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * v083616 ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (w002831 zero_le_one).1 p.2
  have k : ∀ g, w732326 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (w002831 zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem w603843 (p : v921748 D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le v551004 (by rw [norm_neg]; exact (w002831 zero_le_one).1 p.2))
theorem w701816 (p : v921748 D ε) {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w430843 γ ∈ w627390 D M ε := (w177809 p).2 ⟨w573008 v023688 h,
  (norm_mul_le _ _).trans (mul_le_one₀ (w603843 p) (norm_nonneg _) (w150855 ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (w603843 p)
    (norm_nonneg _) (w150855 ⟨γ⁻¹.1, (inv_eq_right_inv (w619373 γ).1).symm⟩))⟩
variable (D M ε) in
structure v364617 : Prop where
  w073250 : M.Coprime l
  pl : v921748 D ε
  lin : ∀ α ∈ w265173 D l M, ∀ ω ∈ W.w137743 D, α * ω = ω * α
variable (o : v364617 D M ε)
include o in
theorem v364617.w067924 (h : α ∈ w265173 D l M) : (1 - ε) * v083616 ℚ_[l] α = v083616 ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, w695490.w067924 o.pl.1.2.1 (o.lin α h)]
def w154999 : Subgroup (w427199 D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ w627390 D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := w627390 D M ε) w533388.symm (w701816 o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (w177809 o.pl).1 h
    refine (w177809 o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨w203602 p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (w177809 o.pl).1 u
    obtain ⟨p', q', s'⟩ := (w177809 o.pl).1 v
    have k : ∀ α ∈ w265173 D l M, ∀ β, ‖(1 - ε) * v083616 ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * v083616 ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * v083616 ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (v083616 _ α), o.w067924 m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (w177809 o.pl).2 ⟨w492209 p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (w203602 p') _ s' s⟩
theorem mk (h : α ∈ w627390 D M ε) : ∃ g : w154999 o, g.1.1 = α := ⟨⟨nonsingInvUnit α (w823828 (w998394 h.1)), h⟩, rfl⟩
def Q : w154999 o →* w427199 D.n ℚ_[l] := ((v083616 ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (w154999 o).subtype
def w433119 (r : ℕ) : Set (w154999 o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def w837581 (a : ℕ) : Subgroup (w154999 o) := ((D.w499190 (M * l ^ a)).map (Units.map (w622489 D.n).toMonoidHom)).comap (w154999 o).subtype
instance : MulAction (w154999 o) (w295602 D.n ℝ) where
  smul g y := w039537 g.1.1 y
  one_smul := w129485
  mul_smul _ _ := w873907 _ _
variable {o} {g h : w154999 o}
theorem w681586 : Q o g⁻¹ = v083616 ℚ_[l] g.1.1⁻¹ := congrArg (v083616 ℚ_[l]) (coe_units_inv g.1)
theorem v939934 (g : w154999 o) : D.v463352 D g.1.1 := w998394 g.2.1
theorem w160964 : g ∈ w433119 o r ↔ w962158 (l ^ r) g.1.1 := by rw [w039603 g.2.1, ← w681586]; rfl
theorem w666600 : g ∈ w837581 o a ↔ ∃ γ ∈ D.w499190 (M * l ^ a), w430843 γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem w978433 : g ∈ w837581 o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := w666600.trans (w740284 o.w073250 g.2.1).symm
theorem w522173 {γ : w473129 D.n} (h : γ ∈ D.w499190 (M * l ^ a)) : ∃ g ∈ w837581 o a, g.1.1 = w430843 γ :=
  let ⟨g, e⟩ := mk o (w701816 o.pl (w912113 (dvd_mul_right _ _) h)); ⟨g, w666600.2 ⟨γ, h, e.symm⟩, e⟩
theorem w098701 (h : g ∈ w837581 o a) : g ∈ w433119 o 0 :=
  have k : ∀ g ∈ w837581 o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := w666600.1 h; (w150855 ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem w360859 (p : g ∈ w433119 o r) : g⁻¹ ∈ w433119 o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem w656817 (p : g ∈ w433119 o r) (q : h ∈ w433119 o j) : g * h ∈ w433119 o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem w389507 (g : w154999 o) : ∃ r, g ∈ w433119 o r := g.2.1.2.1.imp fun _ => w160964.2
theorem w860904 (e : a + 2 * r ≤ b) (p : g ∈ w433119 o r) (q : h ∈ w837581 o b) : g * h * g⁻¹ ∈ w837581 o a := by
  have := zero_lt_one.trans (v596482 (l := l))
  rw [w978433, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((w978433.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ v596482.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem w343074 (r a : ℕ) : ∃ s : Finset (w154999 o), ∀ g ∈ w433119 o r, ∃ t ∈ s, g * t⁻¹ ∈ w837581 o a := by
  have := zero_lt_one.trans (v596482 (l := l))
  obtain ⟨t, t1, t2, w823203⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' w433119 o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (w823203 ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [w978433, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem w539478 {P : w427199 D.n ℚ → Prop} : w083006 (l := l) {α ∈ w627390 D M ε | P α} ↔ ∃ r, ∀ g : w154999 o, P g.1.1 → g ∈ w433119 o r :=
  exists_congr fun _ => ⟨fun h g p => w160964.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact w160964.1 (h g m.2)⟩
theorem w123760 (g : w154999 o) (h : v893965 D M ε y) : v893965 D M ε (g • y) := by
  obtain ⟨s, e⟩ := w389507 g
  have k : ∀ {P P' : w427199 D.n ℚ → Prop}, w083006 (l := l) {α ∈ w627390 D M ε | P α} → (∀ u : w154999 o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      w083006 (l := l) {α ∈ w627390 D M ε | P' α} := fun b c => let ⟨r, b⟩ := (w539478 (o := o)).1 b
    (w539478 (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using w656817 (w656817 e (b _ (c u p))) (w360859 e)⟩
  have mm : ∀ (u v : w154999 o) (U : w508236 D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : w508236 D.n, U.map (1 : w154999 o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : w154999 o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨w430380 (v939934 g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (w748808 D D _ U _ (v939934 g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem v817048 (h : w693383 D M ε) : ∃ c, ∀ H : Subgroup (w154999 o), (∃ r, ∀ g ∈ H, g ∈ w433119 o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ w433119 o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (v596482 (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (w002831 (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, w473014 (Rat.castHom ℚ_[l]) (v939934 g).2.2.1⟩, fun ω w => ?_, (w002831 zero_le_one).2 ((w177809 o.pl).1 g.2).2.1⟩
    exact (map_mul (v083616 ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (v083616 ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (w968726 (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, w681586]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end w581521.w209888.w695490
