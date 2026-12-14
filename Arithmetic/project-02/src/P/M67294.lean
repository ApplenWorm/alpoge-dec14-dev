import P.M69269
import P.M16011

section

open w403962.v724242 w403962.v050459
namespace w595962

open Matrix

section w962366
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' j'' : Matrix κ κ ℝ}
    {E E' a a' b b' f f' h : Matrix κ κ ℤ}
  {k k' : ℕ}

omit [DecidableEq κ] in
private theorem w273198 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem w886192 (R : Type) [Ring R] (hab : a * b = 1) :
    a.map ((↑) : ℤ → R) * b.map (↑) = 1 := by
  rw [← w273198, hab, Matrix.map_one _ Int.cast_zero Int.cast_one]

omit [DecidableEq κ] in
theorem v551114.mul (ha : v551114 j' j'' a) (hb : v551114 j j' b) : v551114 j j'' (a * b) := by
  unfold v551114 at *
  rw [w273198, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem v551114.v308409 (ha : v551114 j j' a) (hab : a * b = 1) : v551114 j' j b := by
  unfold v551114 at *
  have h1 := w886192 ℝ hab
  have h2 := mul_eq_one_comm.1 h1
  calc b.map (↑) * j' = b.map (↑) * (j' * a.map (↑)) * b.map (↑) := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = j * b.map (↑) := by rw [← ha, ← mul_assoc, h2, one_mul]

def w299002 (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ+) :
    Matrix κ κ w200342 →+* Matrix κ κ (ZMod N) :=
  (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).mapMatrix

private theorem w868202 (N : ℕ+) (a : Matrix κ κ ℤ) :
    w299002 κ N (a.map (↑)) = a.map (↑) := rfl

theorem w280816 (hE : w223412 j E k) (k₀ : k ≠ 0) (hf : h * f = 1)
    (w384715 : v551114 j j' f)
    (w952638 : v551114 j j' f') (keep : fᵀ * E' * f = E) {r r' : Matrix κ κ w200342} (hr : IsUnit r)
      {c : w200342}
    (inv : w403993 r c E E) (inv' : w403993 r' c E' E')
      (conj : w290905 r r' f f') {N : ℕ+}
    (hN : 3 ≤ (N : ℕ))
    (table : w299002 κ N r' * f.map (↑) = f.map (↑) * w299002 κ N r) :
      f' = f := by
  have hf' : f * h = 1 := mul_eq_one_comm.1 hf
  unfold w290905 at conj
  unfold w403993 at inv inv'
  have mod : f'.map ((↑) : ℤ → ZMod N) = f.map (↑) := by
    have := congrArg (w299002 κ N) conj
    rw [map_mul, map_mul, w868202, w868202, table] at this
    exact ((hr.map (w299002 κ N)).mul_right_cancel this).symm
  have w987625 : f'ᵀ * E' * f' = E := by
    refine w200342.v439727 (hr.mul_right_cancel
      (((isUnit_transpose r).2 hr).mul_left_cancel ?_))
    have h1 : rᵀ * ((f'ᵀ * E' * f').map (↑) * r) =
        (f'.map (↑) * r)ᵀ * E'.map ((↑) : ℤ → w200342) * (f'.map (↑) * r) := by
      simp only [w273198, transpose_mul, transpose_map, mul_assoc]
    have h2 : (r' * f.map (↑))ᵀ * E'.map ((↑) : ℤ → w200342) * (r' * f.map (↑)) =
        (f.map (↑))ᵀ * (r'ᵀ * E'.map (↑) * r') * f.map (↑) := by
      simp only [transpose_mul, mul_assoc]
    rw [h1, ← conj, h2, inv', ← mul_assoc, inv, ← keep]
    simp only [w273198, transpose_map, mul_smul_comm, smul_mul_assoc]
  have back : hᵀ * E * h = E' := by
    calc hᵀ * E * h = (f * h)ᵀ * E' * (f * h) := by simp only [← keep, transpose_mul, mul_assoc]
      _ = E' := by rw [hf', transpose_one, one_mul, mul_one]
  have one : h * f' = 1 := hE.v157865 k₀ (w396606.1 ((w384715.v308409 hf').mul w952638))
    (by calc (h * f')ᵀ * E * (h * f') = f'ᵀ * (hᵀ * E * h) * f' := by
                simp only [transpose_mul, mul_assoc]
          _ = E := by rw [back, w987625])
    hN (by rw [w273198, mod, w886192 _ hf])
  rw [← one_mul f', ← hf', mul_assoc, one, mul_one]

def v513519 {G : Type} [Group G] (ρ : G →* Matrix κ κ w200342) (N : ℕ+) (hab : a * b = 1) :
    G →* Matrix κ κ (ZMod N) where
  toFun s := a.map (↑) * w299002 κ N (ρ s) * b.map (↑)
  map_one' := by rw [map_one, map_one, mul_one, w886192 _ hab]
  map_mul' s t := by
    have := w886192 (ZMod N) (mul_eq_one_comm.1 hab)
    rw [map_mul, map_mul]
    calc _ = a.map (↑) * w299002 κ N (ρ s) * (b.map (↑) * a.map (↑)) *
            w299002 κ N (ρ t) * b.map (↑) := by
          rw [this, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

theorem w515153 {G : Type} [Group G] {ρ : G →* Matrix κ κ w200342} {N : ℕ+} (hab : a * b = 1)
    {s : G}
    (hs : (ρ s).map (· N) = 1) : v513519 ρ N hab s = 1 := by
  change a.map (↑) * (ρ s).map (· N) * b.map (↑) = 1
  rw [hs, mul_one, w886192 _ hab]

theorem w002014 {G : Type} [Group G] {ρ ρ' : G →* Matrix κ κ w200342} {N : ℕ+}
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : v513519 ρ N hab = v513519 ρ' N hab') (s : G) :
    w299002 κ N (ρ' s) * (b' * a).map (↑) = (b' * a).map (↑) * w299002 κ N (ρ s) := by
  have h0 : a.map (↑) * w299002 κ N (ρ s) * b.map (↑) =
      a'.map (↑) * w299002 κ N (ρ' s) * b'.map
    (↑) :=
    DFunLike.congr_fun h s
  have h1 := w886192 (ZMod N) (mul_eq_one_comm.1 hab)
  have h2 := w886192 (ZMod N) (mul_eq_one_comm.1 hab')
  rw [w273198]
  calc _ = b'.map (↑) * (a'.map (↑) * w299002 κ N (ρ' s) * b'.map (↑)) * a.map (↑) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h0]; simp only [mul_assoc, h1, mul_one]

end w962366

theorem w683817.w756377 {K : w158202} {A : w440208 K} {e : w687479 →+* ℂ} {g : ℕ}
    (F : w683817 A e g)
    {w : w745039 K} (E : w758628 w) (good : w145920 A w) {N : ℕ+}
      (hN : (N : ℕ) < E.p) {s : w115993 K} (hs : w762857 E.e 1 s.1) :
    (F.law s).map (· N) = 1 := by
  have hw : ¬ w267244 w (N : ℕ) := fun h => by
    have := (E.above _).1 h
    have e1 : E.e ((((N : ℕ) : ℤ) : NumberField.RingOfIntegers K) : K) =
      (((N : ℕ) : ℚ_[E.p]) : PadicAlgCl E.p) := by
      simp
    rw [e1, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at this
    exact (Nat.le_of_dvd N.pos this).not_gt hN
  have zero : ∀ m : v589840 g → ℤ, F.torsion (fun i => m i) = 0 := fun m => by
    have := (F.w151986 s 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [← this, show (fun _ : v589840 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero]
  refine ext_of_mulVec_single fun i => ?_
  have := (F.w151986 s N (Pi.single i 1) (Pi.single i 1)).1 (good s ⟨E, hs⟩ N _ hw (by
    rw [← map_nsmul, ← zero (Pi.single i 1)]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N.ne_zero)]))
  have e2 : (fun l => ((Pi.single i 1 : v589840 g → ℤ) l : ZMod N)) = Pi.single i 1 := by
    funext l
    simp [Pi.single_apply]
  rwa [e2, ← one_mulVec (Pi.single i 1 : v589840 g → ZMod N), mulVec_mulVec, mul_one] at this

end w595962

end

section

open w403962.v050459
namespace w595962

open Matrix w826873 RealInnerProductSpace

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] [Fintype G] [DecidableEq G]
    {j : Matrix κ κ ℝ}
  {α : G →* RingAut (w731685 j)} {E : G → Matrix κ κ ℤ} {k : ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem w823548 {X Y : Matrix κ κ ℤ} (k₀ : k ≠ 0) (e : k • X = k • Y) : X = Y :=
  Matrix.ext fun i l => nsmul_right_injective k₀ (congrFun (congrFun e i) l)

private theorem v193183 {E X Y : Matrix κ κ ℤ} (h : w223412 j E k) (k₀ : k ≠ 0)
    (e : E * X = E * Y) : X = Y := by
  obtain ⟨E', hE⟩ := h.exponent
  have c := congrArg (E' * ·) e
  simp only [← mul_assoc, hE, smul_mul_assoc, one_mul] at c
  exact w823548 k₀ c

private theorem w666627 {E E' : Matrix κ κ ℤ} (h : w223412 j E k) (k₀ : k ≠ 0)
    (hE : E' * E = k • 1) :
    E * E' = k • 1 := by
  refine transpose_injective (v193183 h k₀ (neg_injective ?_))
  rw [← neg_mul, ← neg_mul, ← h.alternating, ← transpose_mul, ← transpose_mul, mul_assoc, hE,
    mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]

private theorem w445974 {a : Matrix κ κ ℤ} (ha : a ∈ w731685 j) (E : Matrix κ κ ℤ) :
    jᵀ * (aᵀ * E).map ((↑) : ℤ → ℝ) = (a.map ((↑) : ℤ → ℝ))ᵀ * (jᵀ * E.map (↑)) := by
  rw [← mul_assoc, ← transpose_mul, ← w396606.2 ha, transpose_mul, mul_assoc]
  exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ))

variable (E) in
def w492384 (A B : Matrix G G (w731685 j)) : Prop :=
  ∀ s u, E u * B u s = (A s u : Matrix κ κ ℤ)ᵀ * E s

variable (α E) in
def w996902 : Subring (Matrix G G (w731685 j)) where
  carrier := {A | (∀ γ s u, A (γ * s) (γ * u) = α γ (A s u)) ∧ ∃ B, w492384 E A B}
  mul_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    refine ⟨fun γ s u => ?_, B' * B, fun s u => ?_⟩
    · rw [mul_apply, mul_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft γ)]
      simp [h, h']
    · simp only [mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, transpose_sum,
        Finset.mul_sum,
        Finset.sum_mul, transpose_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, hB', mul_assoc, hB, mul_assoc]
  one_mem' := ⟨fun γ s u => by simp [one_apply, apply_ite (α γ)], 1, fun s u => by
    rcases eq_or_ne s u with rfl | h
    · simp
    · simp [h, h.symm]⟩
  add_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    exact ⟨fun γ s u => by
      simp [h, h'], B + B', fun s u => by simp [mul_add, add_mul, hB s u, hB' s u]⟩
  zero_mem' := ⟨by simp, 0, fun s u => by simp⟩
  neg_mem' := by
    rintro A ⟨h, B, hB⟩
    exact ⟨fun γ s u => by simp [h], -B, fun s u => by simp [hB s u]⟩

theorem w400401 (hE : ∀ s, w223412 j (E s) k) (k₀ : k ≠ 0) :
    ∃ L : (G → w731685 j) →+ w996902 α E, ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)) := by
  choose E' w745764 using fun s => (hE s).exponent
  have e : ∀ s u (a : w731685 j), E u * (E' u * a.1ᵀ * E s) = (k • a).1ᵀ * E s := fun s u a => by
    rw [← mul_assoc, ← mul_assoc, w666627 (hE u) k₀ (w745764 u), smul_mul_assoc, one_mul]
    rfl
  refine ⟨.mk' (fun y => ⟨of fun s u => k • α s (y (s⁻¹ * u)), fun γ s u => by simp [mul_assoc],
    of fun u s => ⟨_, (hE u).w181385 (hE s) (k • α s (y (s⁻¹ * u))).2 (e s u _)⟩, fun s u =>
      e s u _⟩)
    fun y y' => Subtype.ext (Matrix.ext fun s u => ?_), fun _ _ _ => rfl⟩
  simp

omit [Group G] [DecidableEq κ] in
private theorem w401792 {P : G → Matrix κ κ ℝ} (h : ∀ s, (P s).PosDef) :
    (comp G G κ κ ℝ (diagonal P)).PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun ⟨s, i⟩ ⟨u, l⟩ => ?_) fun x hx => ?_
  · rcases eq_or_ne s u with rfl | c
    · simpa using (h s).1.apply i l
    · simp [c, c.symm]
  obtain ⟨⟨s, i⟩, hi⟩ := Function.ne_iff.1 hx
  refine (Finset.sum_pos' (fun u _ => (h u).posSemidef.dotProduct_mulVec_nonneg fun l => x (u, l))
    ⟨s, Finset.mem_univ s, (h s).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩)⟩).trans_eq ?_
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [Finset.sum_eq_single u (fun v _ c => by simp [c.symm]) (by simp)]
  simp

theorem w261796 (hE : ∀ s, w223412 j (E s) k) (k₀ : k ≠ 0)
    (tr : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (move : ∀ γ s u (a b : w731685 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) :
    ∃ F : v415492 (w996902 α E) (EuclideanSpace ℝ ((G × κ) × G × κ)),
      (∀ A, w492384 E A.1 (F.adjoint A).1) ∧
      ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
        (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ) := by
  choose B hB using fun A : w996902 α E => A.2.2
  have back : ∀ A, w492384 E (B A) A.1 := fun A u s => neg_injective <| by
    rw [← neg_mul, ← mul_neg, ← (hE s).alternating, ← (hE u).alternating, ← transpose_mul, hB,
      transpose_mul,
      transpose_transpose]
  have mem : ∀ A, B A ∈ w996902 α E :=
    fun A => ⟨fun γ u s => Subtype.ext <| v193183 (hE (γ * u)) k₀ <| by
    rw [hB, A.2.1, move γ s u _ _ (hB A s u)], _, back A⟩
  let r : w996902 α E →+* Matrix (G × κ) (G × κ) ℤ :=
    (compRingEquiv G κ ℤ).toRingHom.comp ((w731685 j).subtype.mapMatrix.comp (w996902 α E).subtype)
  obtain ⟨F, adjoint, inner⟩ := w919438 r
    (fun A A' e => Subtype.ext (Matrix.ext fun s u => Subtype.ext (Matrix.ext fun i l =>
      congrFun (congrFun e (s, i)) (u, l))))
    (w401792 fun s => (hE s).positive) (fun A => ⟨B A, mem A⟩) fun A => by
      refine ((compRingEquiv G κ ℝ).map_mul _ (of fun u s => (B A u s).1.map (↑))).symm.trans
        (Eq.trans (congrArg _ (Matrix.ext fun u s => ?_))
          ((compRingEquiv G κ ℝ).map_mul (of fun u s => ((A.1 s u).1.map (↑))ᵀ) _))
      rw [diagonal_mul, mul_diagonal, of_apply, of_apply, ← w445974 (A.1 s u).2, ← hB,
        mul_assoc]
      exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine ⟨F, fun A => adjoint ▸ hB A, fun A C => ?_⟩
  have w922021 : (⟨B ⟨B C, mem C⟩, mem _⟩ : w996902 α E) = C :=
    Subtype.ext (Matrix.ext fun u s =>
      Subtype.ext (v193183 (hE u) k₀ ((hB _ s u).trans (back C s u).symm)))
  rw [inner, adjoint, w922021, ← map_mul, trace, Fintype.sum_prod_type, Int.cast_inj]
  have diagonal :
    ∀ s, ((A * C).1 s s : Matrix κ κ ℤ).trace = ((A * C).1 1 1 : Matrix κ κ ℤ).trace := fun s => by
    rw [← tr s ((A * C).1 1 1), ← (A * C).2.1, mul_one]
  refine (Finset.sum_congr rfl fun s _ => diagonal s).trans ?_
  simp [mul_apply, trace_sum]

theorem w326537 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : v415492 (w996902 α E) V}
    (inner : ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
      (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ))
    {L : (G → w731685 j) →+ w996902 α E} (hL : ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)))
      (dual : w071226 j k)
    (φ : w996902 α E →+ ℤ) :
      ∃ C, ∀ A, ⟪F.embed A, F.embed C⟫ = (Fintype.card G * k * k * k : ℕ) * φ A := by
  choose b hb using fun u => dual ((φ.comp L).comp (AddMonoidHom.single (fun _ => w731685 j) u))
  refine ⟨F.adjoint (L fun v => α v (b v⁻¹)), fun A => ?_⟩
  have row : L (A.1 1) = k • A := Subtype.ext (Matrix.ext fun s u => by
    rw [hL, ← A.2.1, mul_one, mul_inv_cancel_left]
    rfl)
  have one : ∀ u, (A.1 1 u * (L fun v => α v (b v⁻¹)).1 u 1 : Matrix κ κ ℤ).trace =
      k * (k * φ (L (Pi.single u (A.1 1 u)))) := fun u => by
    rw [hL, mul_one, inv_inv, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      RingAut.one_apply,
      AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb, nsmul_eq_mul]
    rfl
  rw [inner, Finset.sum_congr rfl fun u _ => one u, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum,
    ← map_sum,
    Finset.univ_sum_single, row, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

theorem w265929 (hE : ∀ s, w223412 j (E s) k) (k₀ : k ≠ 0) {r m : ℕ}
    {x y : Fin r → w996902 α E} {w ε : w996902 α E} (hε : ∀ s u, ε.1 s u = k • 1)
    (hy : ∀ i, w492384 E (x i).1 (y i).1) (hx : ∀ i, x i * ε = (Fintype.card G * k) • x i)
    (hw : w * ∑ i, y i * x i = m • ε) : ∃ X : Matrix κ κ ℤ,
      X * ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) =
        (m * k * k) • 1 := by
  have const : ∀ i s u, (x i).1 s u = α s ((x i).1 1 1) := fun i s u => by
    have e : ∀ u, ∑ v, k • (x i).1 s v = (Fintype.card G * k) • (x i).1 s u := fun u => by
      refine Eq.trans (Finset.sum_congr rfl fun v _ =>
        ?_) (congrFun (congrFun (congrArg Subtype.val (hx i)) s) u)
      change _ = (x i).1 s v * ε.1 v u
      rw [hε, mul_smul_comm, mul_one]
    rw [← (x i).2.1, mul_one]
    exact Subtype.ext (w823548 (mul_ne_zero Fintype.card_ne_zero k₀)
      (congrArg Subtype.val ((e u).symm.trans (e s))))
  generalize hS : ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = S
  choose E' w745764 using fun s => (hE s).exponent
  have w697876 : ∀ u, E u * (∑ i, y i * x i).1 u 1 = S := fun u => by
    simp only [← hS, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Matrix.sum_apply, mul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, hy, const i s u, const i s 1]
  generalize ∑ i, y i * x i = h at hw w697876
  have e : ∑ u, (w.1 1 u).1 * (h.1 u 1).1 = m • k • (1 : Matrix κ κ ℤ) := by
    have e := congrArg (fun A : w996902 α E => (A.1 1 1).1) hw
    simpa only [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_finsetSum,
      AddSubmonoidClass.coe_nsmul,
      Matrix.smul_apply, hε, OneMemClass.coe_one] using e
  refine ⟨∑ u, w.1 1 u * E' u, ?_⟩
  rw [Finset.sum_mul, mul_comm, mul_smul, mul_smul, ← e, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← w697876 u, mul_assoc, ← mul_assoc (E' u), w745764, smul_mul_assoc, one_mul, mul_smul_comm]

omit [DecidableEq G] in
theorem w998869 (hE : ∀ s, w223412 j (E s) k) {r m : ℕ} (m₀ : 0 < m)
    {y : Fin r → G → w731685 j} {X : Matrix κ κ ℤ}
    (key : X * ∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s = m • 1) :
    w223412 j (∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s) m.factorial := by
  refine ⟨?_, (PosSemidef.posDef_iff_det_ne_zero ?_).2 ?_, ?_⟩
  · simp [transpose_sum, (hE _).alternating, mul_assoc]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    simp only [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun s _ => ?_
    rw [map_mul, ← mul_assoc, show jᵀ * (Int.castRingHom ℝ).mapMatrix _ = _ from w445974
      (y i s).2 _]
    exact (hE s).positive.posSemidef.conjTranspose_mul_mul_same _
  · rw [det_mul]
    refine mul_ne_zero (left_ne_zero_of_mul ((det_mul jᵀ _).symm.trans_ne
      (hE 1).positive.det_pos.ne')) ?_
    rw [← Int.cast_det, Int.cast_ne_zero]
    refine right_ne_zero_of_mul (a := X.det) ?_
    rw [← det_mul, key, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one]
    positivity
  · obtain ⟨q, hq⟩ := Nat.dvd_factorial m₀ le_rfl
    exact ⟨q • X, by rw [smul_mul_assoc, key, smul_smul, mul_comm, ← hq]⟩

def w342337 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * w532063 (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

private theorem w026252 : Computable w342337 :=
  have hf : Computable fun t : ℕ => t.factorial := w470174.w910520 .id
  have h4 : Computable fun t : ℕ => t * t * (t * t) :=
    w470174.w912365 (w470174.w912365 .id .id)
    (w470174.w912365 .id .id)
  have hc : Computable fun t : ℕ => w532063 (t * t * (t * t)) :=
    w637368.comp h4
  w470174.w760388 (w470174.w912365
    (w470174.w912365 (w470174.w912365
    (w470174.w912365 .id hf) hf) hf) hc) (w470174.w760388 h4
    (w470174.w912365 .id hf))

theorem w447356 : w002739 := by
  have hf : Computable fun t : ℕ => t.factorial := w470174.w910520 .id
  have hs : Computable fun t : ℕ => w382235 (w342337 t) :=
    w688893.comp w026252
  refine ⟨_, w470174.w912365 (w470174.w912365
    (w470174.w910520 hs) hf) hf, fun κ G _ _ _ _ j α E t hκ hG dual hE tr move =>
    ?_⟩
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := w400401 (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := w261796 hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have w952553 : F.w179268 (w342337 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := w664799 dim v415492.v846831 (by
      positivity) (w326537 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    w952553.w460251 (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := w265929 hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, w998869 hE (by positivity) key⟩

end w595962

end
