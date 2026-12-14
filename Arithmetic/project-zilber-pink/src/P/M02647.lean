import P.M87612
import P.M00724

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w012929
open Matrix Complex Filter Topology w298079
open w810138.w468798 (w906474 w069117 w578552 w926505)
open w581521.N.w019269 (w863079 w402188)
open w581521.w964983.P (w350410)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem w160093 (A : Matrix m n ℂ) : w906474 ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem v922937 (A : Matrix l m ℂ) (h : w906474 ℂ F s) :
    w906474 ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, w069117 ℂ (fun y => A * F y) x v = A * w069117 ℂ F x v :=
  ((w578552 ℂ E s).1 l m n _ F (w160093 A) h).imp_right fun k x hx v => by
    rw [k x hx, show w069117 ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [w069117], Matrix.zero_mul, zero_add]
theorem w053112 [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : w906474 ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    w906474 ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      w069117 ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → w069117 ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := v922937 G h
  obtain ⟨w747348, w583709⟩ := v922937 (A * G) h
  obtain ⟨c1, c2⟩ := (w578552 ℂ E {q}).1 _ _ _ _ _ a1 (((w578552 ℂ E {q}).2.2 n _ w747348).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := w926505 ℂ E n _ q v w747348 u
  have e1 : G * w069117 ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * w069117 ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (w069117 _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, w583709 q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def w902096 (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem w902096.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : w902096 S F F') (k : w902096 S G G') :
    w902096 S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem w902096.v159054 {F F' : E → Matrix m m ℂ} (h : w902096 S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : w063846} (K : w151962 D) (w109143 : N.w781405)

theorem w830623 (s : Set (ℂ × (Fin K.N → ℂ))) : w906474 ℂ K.v795964 s := ((w578552 ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  w863079.e2 (w402188.2 ((v783488.w690583.v957874 K.B.mulVecLin _).comp analyticAt_snd)) i j) (w160093 _)).1
include w109143
theorem w748129 (p q : ℂ × (Fin K.N → ℂ)) : w069117 ℂ K.v795964 p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.w343292, w074524 (v567050 K _) (v567050 K _), L.w611040]
  have t := w881442 c (v509967 w109143 (v567050 K _)) (by rw [← L.w512220, ← mulVec_add, v509967 w109143 (v567050 K _)])
    (by rw [← L.w550753, ← mulVec_sub, v509967 w109143 (v567050 K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [w063846.e2, mulVec_add, mulVec_smul, L.w512220, L.w758509, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.w019269.v460242 (c := K.v795964 p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (w830623 K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [w151962.v795964, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem w124970 (x : ℂ × w295602 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : w069117 ℂ K.v795964 p (K.V x p) =
    ad D.L ℂ x.2 * K.v795964 p - K.v795964 p * (K.A.map star * (ad D.L ℂ x.2 * K.v795964 p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.v795964 p)).trace) := by
  obtain ⟨p1, p2⟩ := w908218 K
  have i := mul_eq_one_comm.1 (v783488.w851393.w116488 D.mem (N.w019269.w466634 (N.w019269.w778835 w350410) (v567050 K p.2)))
  rw [w748129 K w109143, w475575, w854309]
  have g := ((w109143 D).1 _ (v509967 w109143 (v567050 K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← w854309 K b, v567050]
  have k := w655450 w350410 (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.v132842 D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.v132842 D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, w964983.P.w925231 w350410 (v567050 K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.w550753, mul_sub, w094153 m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [w151962.v795964, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.v132842 D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem v795964 (ch : N.w722121) : w920562 := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have w085608 : ∀ y ∈ D.X, ∀ s, K.v795964 (s, K.cd y) = w964983.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, w079641⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.v795964 (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.v795964 (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [w085608 _ c.ok.1, w085608 _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← v761929 K c w109143 ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have w166225 : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← w079641, ← v182749, w085608 _ c.ok.1, (w298079.v795964 K w109143 ch c.ok.1).2.2, w066042]
  have w285968 : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, w166225, det_one]
  have n0 := left_ne_zero_of_mul_eq_one w285968
  have w464246 : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((w578552 ℂ _ {q}).2.2 _ _ (v922937 _ (w830623 K _)).1).1 q rfl
  have R := fun q => w053112 ((K.A.map star).map c.σ) c.h⁻¹ (w830623 K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, w773707.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (w600122 (c.σ : ℂ →+* ℂ) x.2)
  have ev := (w464246 _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.v795964 · i a), fun p => (c.h⁻¹ * K.v795964 p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, w823203⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : w295602 D.n ℂ => w902096.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have w066881 := fun x => w902096.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((w551250.w081804 _ _ K.V (w502328 K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (w551250.w967150 a), .of_eq (w551250.w967150 _)⟩⟩,
    fun i a => ⟨w830623 K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (w902096.mul t2 (w066881 x.2) i a),
      .of_forall fun q => congrFun₂ (w124970 K w109143 x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (w124970 K w109143 _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((w464246 _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem w823203 (sub_mem (t1 x.1) (w066881 x.2).v159054),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (w124970 K w109143 x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ w079641 i a).trans (by rw [← inv_eq_right_inv w166225])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one w285968))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, w285968, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := w972899 (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (w464246 q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (w124970 K w109143 _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.v795964 q * ((K.A.map star).map c.σ * c.h⁻¹ * K.v795964 q)⁻¹))))
  rw [(w124970 K w109143 _ q).2]
  push_cast
  ring

end w581521.w240050.w012929
