import P.M69088
import P.M98117

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing
open w933418 (w940399 v159054 v083616 w289150 Over w605271)
open w692049 (w277309)

abbrev w218171 := ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → Prop
abbrev w820043 (P : w218171) : Prop := w632955 fun e _ => P e
theorem w820043.v873474 {P Q : w218171} (a : w820043 P) (b : w820043 Q) : w820043 fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem w820043.mono {P Q : w218171} (a : w820043 P) (h : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p), P e → Q e) : w820043 Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem w377627 : w820043 fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem w233179 : v974137 I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem w988352 (h : v974137 I x y) : v974137 I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem w141780 (h : v974137 I x y) (k : v974137 I y z) : v974137 I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem w595010 (h : v974137 I x y) (η : R' →+* R) : v974137 I (x.comp η) (y.comp η) := fun f => h (η f)
theorem w445489 (h : v974137 I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : v974137 J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem w116545 {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem w630808 {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  w116545 β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ}
theorem w382937 (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.w285451 _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.w285451 _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem w858843 (s : w681938) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem w813319 (s : w681938) {A : Type} [CommRing A] {g : w427199 s.s.N A} : w933418.w925180 g ↔ w925180 s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem w644635 (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem w591178 (e : Loc p) (k : w427199 e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem v338785 (e : Loc p) (g h : w427199 e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem w001912 (e : Loc p) (k : w427199 e.s.N e.W) : (k.map e.w836620).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : w427199 D.n ℚ} {y y' : w295602 D.n ℝ} {γ : w473129 D.n}
theorem w925025 {v : w933418.v921748 p} {j} (h : w605271 v 𝒞 y) : w933418.w467740 v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem w972745 {v : w933418.v921748 p} {j} (h : w933418.w467740 v 𝒞 M j y y') : w933418.w467740 v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem w569985 {s : w933418.v088177} {E} (h : w933418.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem w233892 (h : w940399 D D d α) : v083616 α * v083616 α⁻¹ = 1 := by rw [← w728465, w518282 h, w501138]
theorem w625542 (h : w940399 D D d α) : v083616 α⁻¹ * v083616 α = 1 := mul_eq_one_comm.1 (w233892 h)
theorem w525376 {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : w940399 D D d α) (k : E * v083616 α = E' * v083616 α) : E = E' := by
  simpa only [Matrix.mul_assoc, w233892 h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * v083616 α⁻¹) k
theorem w081288 (h : w940399 D D d α) : v159054 α⁻¹ (v159054 α y) = y := by rw [← w354353, w840396 h, w221738]
theorem w514161 (h : w940399 D D d α) (k : 0 < d') : w940399 D D (d * d') α := mul_one α ▸ w138600 h (w089934 k)
theorem w852945 (h : D.Hom D α) : v083616 α * D.w046811 y = D.w046811 (v159054 α y) * v083616 α := by
  have k : ∀ v, v083616 α * ad D.L ℂ v = ad D.L ℂ (v083616 α *ᵥ v) * v083616 α := fun v => by
    have a : ∀ x : w295602 D.n ℚ, v083616 (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.w963047, mulVec_smul, L.w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg v083616 (h.1 (Pi.single i 1))
    rw [w728465, w728465, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [w063846.w046811, k]
  congr 2; ext i; simp [v337716, v159054, mulVec, dotProduct]
theorem w952282 (s : w681938) {E E'} {Γ : w427199 s.s.N ℂ} {c : ℂ} (f : w933418.Frame s.s y E) (f' : w933418.Frame s.s (v159054 α y) E') (h : D.Hom D α)
    (k : c • (E' * v083616 α) = Γ * E) : w933418.w925180 Γ := by
  obtain ⟨S, hS⟩ := w569985 f
  obtain ⟨S', hS'⟩ := w569985 f'
  let Q : w427199 s.s.N ℂ → w427199 s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have w731930 : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : w427199 m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, w933418.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ v337716 y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ v337716 y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := w569985 f
    have z : ∀ X : w427199 s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← w731930 E (-D.w046811 y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [v132842, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← w731930 E (D.w046811 y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ v337716 y)
  set J' := ad s.s.L ℂ (E' *ᵥ v337716 (v159054 α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (w852945 h)
  have u : IsUnit (w825663 s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (w825663 s.s.L S).det = ((w825663 s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 s.s.L ℤ)).symm
    have := s.hH.1.w825663
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → w825663 s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.w779923 _ _ _ (left_ne_zero_of_mul z); have := s.s.w779923 _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, w825663 s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * w825663 s.s.L ℂ := fun x => by
    rw [w731930 _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.w003932, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : w427199 s.s.N ℂ) b, w825663 s.s.L ℂ * X = Yᵀ * w825663 s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have w120991 : ∀ (X : w427199 s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := w120991 _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← w731930 Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ v337716 y)); rw [L.w846479, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := w120991 _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, w731930 Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : w579524 D 𝒞 p} {a : w289150 e.w 𝒞 e.s L} {b : w289150 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : w387038 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : w300491 e}
theorem w399798 (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using h)
theorem w356084 {j : ℕ} (h : w940399 D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, w153377 q 1 (w342685 p α)) (u' : ∀ q, w153377 q 1 (w342685 p α⁻¹)) :
    w940399 D D (p ^ j) α := by
  have k : ∀ α : w427199 D.n ℚ, (∃ A, w277309 A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, w153377 q 1 (w342685 p α)) → ∃ A, w277309 A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => w912447.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (w399798 c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine w454609 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (w968726 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := w991203.1 h
  exact w991203.2 ⟨pow_pos v387606.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem w966360 {k} (h : k ∈ w784683 D p L) (l : M ∣ L) : k ∈ w784683 D p M :=
  ⟨h.1, w206640.2 fun q => (w206640.1 h.2.1 q).mono (w631263 q l), h.2.2⟩
theorem w031279 (h : γ ∈ D.w499190 M) : w342685 p (w430843 γ) ∈ w784683 D p M :=
  ⟨w803180 (w316940 h), w977139 h v387606, w396064.2 fun _ => by rw [w803080 (w316940 h), w002485]; exact w719297 _⟩
theorem w642268 (h : a.w662836 x y E) : w605271 e.w 𝒞 y := (a.fr _ _ _ h).1
theorem w035550 (h : a.w662836 x y E) : y ∈ D.X := (w642268 h).elim fun _ c => c.1
theorem v745273 (h : a.w662836 x y E) {A B : w427199 e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := w569985 (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : w387038 e => M * S) k
theorem w660725 (h : a.w662836 x y E) : a.w662836 x y' E' ↔ ∃ γ ∈ D.w499190 L, y' = v159054 (w430843 γ) y ∧ E' * v083616 (w430843 γ) = E := by
  simp only [w149260, w743427]; exact (a.fr _ _ _ h).2.2 y' E'
theorem w753157 (u : γ ∈ D.w499190 L) (h : a.w662836 x (v159054 (w430843 γ) y) E) : a.w662836 x y (E * v083616 (w430843 γ)) := (w660725 h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← w002485, w081288 (w316940 u)], by rw [← w002485, Matrix.mul_assoc, w233892 (w316940 u), Matrix.mul_one]⟩
theorem w101858 : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ v974137 (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem w739387 (h : a.w662836 x y E) (s : w933418.w467740 e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.w662836 x' y' E') ∧ v974137 (maximalIdeal _) x' x := by
  simpa only [w101858] using (a.w739387 _ _ _ h y').1 s
theorem w118672 (h : a.w662836 x y E) (h' : a.w662836 x' y E') (m : v974137 (maximalIdeal _) x x') : x = x' :=
  (w739387 h' (w925025 (w642268 h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, w233179⟩
theorem w679049 (h : a.w662836 x y E) (h' : a.w662836 x' y' E') (m : v974137 (maximalIdeal _) x x') : w933418.w467740 e.w 𝒞 L 0 y y' :=
  (a.w739387 _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, w101858.2 (w988352 m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => w118672 t h' (w141780 (w101858.1 u) m)⟩
theorem w548916 {b : w289150 e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : w940399 D D d α) (m : y ∈ D.X) (o : b.w662836 z (v159054 α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.w662836 x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.w369873.w548916 M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem v714144 (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem w320527 : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : w427199 e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, v714144, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (w221738 y).symm ▸ h, by
    rw [w501138, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem w174498 (o : Over a b η g α) : w231902 e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem w628838 (o : Over a b η g α) : w925180 e.H e.μ g.1 := (w813319 e.tow681938).1 o.2.1
theorem w848484 (o : Over a b η g α) (φ φ' i) : w373940 e.H (e.v157470 a φ) (e.v157470 b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← v714144 (a := a) i] at this
theorem w308509 {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem w137143 {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (w308509 x)
def v481252 (α : w427199 D.n ℚ) (P : w300491 e) : w300491 e := ⟨v159054 α P.y, w342685 p α * P.a, P.E * v083616 α⁻¹⟩
theorem w337390 (h : w940399 D D d α) : (v481252 α P).E * v083616 α = P.E := by rw [v481252, Matrix.mul_assoc, w625542 h, Matrix.mul_one]
theorem w747903 (h : w940399 D D d α) (c : d.Coprime p) : Eq P (v481252 α P) := ⟨d, c, α, h, rfl, rfl, w337390 h⟩
theorem w007758 (u : γ ∈ D.w499190 M) (h : Q.y = v159054 (w430843 γ) P.y ∧ Q.a = w342685 p (w430843 γ) * P.a ∧ Q.E * v083616 (w430843 γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, w316940 u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, w150567, (w221738 _).symm, by rw [w410623, one_mul], by rw [w501138, Matrix.mul_one]⟩
theorem w237871 (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, w991288 k, by rw [h1, w081288 k],
  by rw [h2, ← mul_assoc, w753809 k, one_mul], by rw [← h3, Matrix.mul_assoc, w233892 k, Matrix.mul_one]⟩
theorem v475396 (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, w731638⟩ := h'
  ⟨_, c'.mul_left c, _, w138600 k' k, by rw [g1, h1, w354353], by rw [g2, h2, w439922, mul_assoc], by
    rw [w728465, ← Matrix.mul_assoc, w731638, h3]⟩
theorem w344974 (h : Eq P Q) (θ) : Eq (P.v475459 θ) (Q.v475459 θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem w911472 (h : Eq P Q) (g) : Eq (P.v099498 g) (Q.v099498 g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem w997771 (h : Eq P Q) (o : P.v364617) : Q.v364617 := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.w236842 d α _ k o.1, h2 ▸ w893178 (w803180 k) o.2⟩
theorem w400288 {c z h} (t : Eq P Q) (u : w588642 P c z h) : w588642 Q c z h :=
  let ⟨u1, w780697, T, w991243, u4⟩ := u; ⟨u1, w997771 t w780697, T, v475396 (w237871 t) w991243, u4⟩
theorem w875217 {h b} (t : Eq P Q) (u : w704268 P h b) : w704268 Q h b := let ⟨u1, c, z, w780697, w991243⟩ := u; ⟨u1, c, z, w400288 t w780697, w991243⟩
variable (h3 : 3 < p)
include h3
theorem v456095 (i : w605271 e.w 𝒞 y) (u : γ ∈ D.w499190 3) (f : y = v159054 (w430843 γ) y) : w430843 γ = 1 := w897329 ((w773678 v387606 h3 fun M l => w977139
  (w912113 (dvd_mul_left M 3) (((e.w883369.w719260 M 0 l.2.2).1 y y (w925025 i)).2 γ u (by
    rw [← w149260, ← f]; exact w925025 i)).1) v387606).trans w410623.symm)
theorem w918133 (l : 3 ∣ L) (h : a.w662836 x y E) (h' : a.w662836 x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (w660725 h).1 h'
  rw [v456095 h3 (w642268 h) (w912113 l u) t, w501138, Matrix.mul_one]
theorem w121208 (l : 3 ∣ L) (o : Over a b η g α) (h : a.w662836 x y E) :
    ∃ E', b.w662836 (x.comp η) (v159054 α y) E' ∧ E' * v083616 α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, w918133 h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem w463428 (l : 3 ∣ L) (o : Over a b η g 1) (h : a.w662836 x y E) : b.w662836 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := w121208 h3 l o h
  rwa [← u, w501138, Matrix.mul_one, ← w221738 y]
theorem w782293 (h : Eq P Q) (u : P.a ∈ w784683 D p 3) (v : Q.a ∈ w784683 D p 3) :
    ∃ γ ∈ D.w499190 3, Q.y = v159054 (w430843 γ) P.y ∧ Q.a = w342685 p (w430843 γ) * P.a ∧ Q.E * v083616 (w430843 γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := w728312 k c three_pos (w915672 h3) (by
    have := w459576 v (w520097 h3 u); rwa [t.2.1, mul_assoc, w282462 h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem w627938 {c z h} (t : w588642 P c z h) (u : P.a ∈ w784683 D p 3) : ∃ E, c.w662836 z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := w782293 h3 t u v
  exact ⟨_, w753157 m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem w531663 {k k'} (h : k ∈ w784683 D p 3) (h' : k' ∈ w784683 D p 3) : w929197 M k k' ↔ k'⁻¹ * k ∈ w784683 D p M :=
  have i := w520097 h3 h'
  ⟨fun t => ⟨(w459576 i h).1, w206640.2 fun q => w994853 h3 h'.1 ▸ (w238908 (norm_nonneg _)).w040872 (w206640.1 t q) (norm_nonneg _)
    (w367226 i) (w367226 h'), (w459576 i h).2.2⟩, fun t => w206640.2 fun q => by
      have := (w238908 (a := k') (norm_nonneg _)).w040872 (w206640.1 t.2.1 q) (norm_nonneg _) (w367226 h') w701782
      rwa [← mul_assoc, w282462 h3 h'.1, one_mul, mul_one] at this⟩

end w581521.w380013.X
