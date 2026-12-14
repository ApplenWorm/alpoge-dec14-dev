import P.M54230
import P.M59891
import P.M72960
import P.M96109

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w837581
open Matrix Complex Filter Topology w581521.w240050.Ab
open w964983 (v930430)
open w964983.P (w893910)
open v783488.w851393 (w206181)

structure w947202 : Prop where
  cn : w964983.w731612
  w040329 : w650551
  w648164 : w410158
  f670928 : w348088
  it : w291498
  rk : w094337
  un : w747509
  w384715 : w705571
  w283160 : w846882
  el : w159209
variable {D : w063846} (K : w151962 D) (H : w947202) {k w r : ℕ} {f f' g g' : w585939 D} {x y y' : w295602 D.n ℝ} {c d : w773707 D} {a : w427199 D.n ℚ}
  {β γ : w473129 D.n} {e : w427199 D.n ℝ} {θ η : w295602 D.n ℝ → Fin r → ℂ} {h h' : w427199 D.n ℂ}

theorem v182749 (σ : ℂ ≃+* ℂ) (A B : w427199 D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem w236964 (σ : ℂ ≃+* ℂ) : (v083616 D a).map σ = v083616 D a := Matrix.ext fun i j => by simp [v083616, w343542]
theorem w728465 (a b : w427199 D.n ℚ) : v083616 D (a * b) = v083616 D a * v083616 D b :=
  (congrArg (·.map ofReal) (L.w932100 a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem w256392 (γ : w473129 D.n) : w343542 (w430843 γ) = L.w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w510114 (γ : w473129 D.n) : v083616 D (w430843 γ) = v930430 D γ := Matrix.ext fun i j => by simp [v083616, w343542, w430843, v930430]
theorem w536385 : v276258 D (w343542 (w430843 γ)) k f = w964983.v276258 D γ k f := by rw [w256392, w240050.K.w081364]
theorem w889667 : v522024 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem w414819 (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.w499190 3) (hx : x ∈ D.X) : w964983.v276258 D γ k f x = w964983.v276258 D γ k g x :=
  congrArg (· / _) (e _ (w893910 (w206181 m) hx))
theorem w824927 {A B Z E : w427199 D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem w982017 (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem w965241 (m : γ ∈ D.w499190 3) : w872068 D (w430843 γ) := (H.el D).2.2.1 γ m
theorem w425014 (q : w872068 D a) : w964983.w379299 D (w343542 a) := ((H.el D).2.1 a q).2.1
theorem w499379 (m : f ∈ D.w414667) (hx : x ∈ D.X) : w608761 D f x := (H.it D f).1.1 m.1 x hx
theorem w390118 (m : f ∈ D.w414667) (m' : g ∈ D.w414667) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ w889667 isPreconnected_connectedComponentIn (fun _ h => ⟨w499379 H m h, w499379 H m' h⟩) y hy e
theorem w006465 {ι : Type} [Finite ι] {f : ι → w585939 D} (h : ∀ i, w879198 D k (f i)) : ∃ Γ : Subgroup (w473129 D.n),
    Γ.relIndex (D.w499190 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, w964983.v276258 D γ k (f i) x = f i x := by
  let Γ : Subgroup (w473129 D.n) :=
    { carrier := {γ | γ ∈ D.w499190 3 ∧ ∀ i, ∀ x ∈ D.X, w964983.v276258 D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [w240050.K.w081364, L.w533388, w240050.K.w944984 H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (w681958 H.cn b.1 hx).symm.trans ((w414819 (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (w414819 (a.2 i) (inv_mem a.1) hx).symm.trans (w868073 H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => w964983.v276258 D γ k (f i) y) '' D.w499190 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (w681958 H.cn q'.out.2 hx).symm.trans ((w414819 (g := w964983.v276258 D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using w868073 H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem w957165 (j : K.J c k f f') : w608761 D f c.y ∧ w608761 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.w648164 D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem w317114 (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (w399097 K H.w648164 (((w957165 H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : w773707 D) (h : d.y = c.y') : ∃ u : w773707 D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, w780697, w991243, u4, -, w801816, w287050⟩ := (H.w648164 D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', w747348, w583709, w462446, w810668, w623347, w355749⟩ := (H.w648164 D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, w490815, -, w269817, v6⟩ := (H.w648164 D K u).2.2.2.2.2.2.2.1 d' (w583709.trans w991243.symm)
  have ev : v = c := w999103 K (by rw [v1, u1, w747348]; ext z; simp) (v2.trans w780697) (v3.trans (w462446.trans h)) (by
    rw [w490815, w810668, w747348, u4, ← v182749, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.w648164 D K c).1 (d.σ.injective (by
      rw [w269817, w747348, map_mul, RingEquiv.apply_symm_apply, w801816, mul_assoc, mul_comm (K.lam d), w623347, mul_one]))
  exact ⟨u, u1, w780697, w991243, u4, w801816, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((w355749 _ _ _).1 j), fun i => w287050 _ _ _ _ i j⟩⟩
theorem mk (c : w773707 D) (a : N.v298013 D h) (hy : y ∈ D.X) (t : N.w165337 D h y y') {l : ℂ} (w702372 : l ≠ 0) : ∃ d : w773707 D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', w608761 D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • w367446 D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, w531433⟩ := (H.w648164 D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : w773707 D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 w702372, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) w531433).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.w648164 D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem w887551 (q : w872068 D a) (hx : x ∈ D.X) : w367446 D (v083616 D a) k f x = v276258 D (w343542 a) k f x :=
  congrArg (f · / _) (H.w040329 D K _ (w298079.w864430 (w425014 H q).1) x hx _ (w298079.w047997 ((w425014 H q).2 x hx))).1
theorem w754151 (c : w773707 D) (q : w872068 D a) (hy : y ∈ D.X) : ∃ m : w773707 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = w343542 a *ᵥ y ∧ m.h = v083616 D a ∧
    K.lam m = 1 ∧ ∀ k f, w608761 D f (w343542 a *ᵥ y) → K.J m k (v276258 D (w343542 a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (w298079.w864430 (w425014 H q).1) hy (w298079.w047997 ((w425014 H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (w887551 K H q hx).symm)⟩
omit K in
theorem v276023 (w140793 : w705121 D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.f670928 D e w140793).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem w745872 (c : w773707 D) (w140793 : w705121 D e) (q : w872068 D a) : v083616 D a * e.map ofReal = e.map ofReal * v083616 D a :=
  let ⟨_, a, _, _, d, _⟩ := w754151 K H c q c.ok.1
  d ▸ v276023 H w140793 a
theorem pre (q : w872068 D a) (hy : y ∈ D.X) (e : d.y = w343542 a *ᵥ y) : ∃ u : w773707 D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * v083616 D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (v276258 D (w343542 a) k f) f' := by
  obtain ⟨m, m1, w066881, w894543, w258653, w743280, w399601⟩ := w754151 K H d q hy
  obtain ⟨u, u1, w780697, w991243, u4, w801816, w287050⟩ := comp K H m d (e.trans w894543.symm)
  exact ⟨u, by rw [u1, m1]; rfl, w780697.trans w066881, w991243, by rw [u4, w258653, w236964], by rw [w801816, w743280, map_one, one_mul],
    fun k f f' j => (w287050 _ _ _ _ j).2 (w399601 k f (e ▸ (w957165 H j).1))⟩
theorem post (c : w773707 D) (q : w872068 D a) : ∃ u : w773707 D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = w343542 a *ᵥ c.y' ∧ u.h = v083616 D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.w414667, K.J u k f f' ↔ K.J c k f (v276258 D (w343542 a) k f') := by
  obtain ⟨m, m1, w066881, w894543, w258653, -, w399601⟩ := w754151 K H c q c.ok.2.1
  obtain ⟨u, u1, w780697, w991243, u4, -, w287050⟩ := comp K H c m w066881
  exact ⟨u, by rw [u1, m1]; rfl, w780697, w991243.trans w894543, by rw [u4, w258653, m1]; rfl,
    fun k f f' p => w287050 _ _ _ _ (w399601 k f' (w499379 H p (w894543 ▸ m.ok.2.1)))⟩
theorem w903317 (q : w872068 D a) (s : d.σ = c.σ) (e : d.y = w343542 a *ᵥ c.y) : ∃ T : w773707 D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * v083616 D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (v276258 D (w343542 a) k f) f'') := by
  obtain ⟨u, u1, w780697, w991243, u4, w801816, w287050⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, w560602, w531508, w142267⟩ := (H.w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, w823203, w748634, w874698, w673434⟩ := comp K H c' u (w780697.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, w823203.trans w991243, ?_, by
    rw [w874698, u1, s, w801816, mul_right_comm, w531508, one_mul], fun k f f' f'' j => (w673434 _ _ _ _ (w287050 _ _ _ j)).trans (w142267 _ _ _).symm⟩
  rw [w748634, u4, w560602, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : w053045 3 k θ)
include B
theorem w312434 (w140793 : w705121 D e) (w707046 : K.w031389 c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (w083718 : K.w031389 d k η θ) : ∃ β ∈ D.w499190 3,
    d.y' = v089970 β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = v930430 D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (w964983.v276258 D β w f')) := by
  obtain ⟨c', a1, a2, a3, w560602, -, w142267⟩ := (H.w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨d', w747348, w583709, w462446, w810668, -, w355749⟩ := (H.w648164 D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, w042049⟩ := H.un D K k r θ B e c' d' η w140793 (fun i => (w142267 _ _ _).1 (w707046 i)) (by rw [a1, w747348, s])
    (by rw [a3, w462446, p]) fun i => (w355749 _ _ _).1 (w083718 i)
  refine ⟨β, m, by rw [← a2, ← w583709, p1], fun z => w824927 c.ok.2.2.1.1 d.ok.2.2.1.1 (v276023 H w140793 z) ?_, ?_⟩
  · rw [w560602, w810668, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [w142267, w355749, w042049]
include K in
theorem w194604 (v : k ∣ w) (m : w879198 D w f) (q : w872068 D a) : w879198 D w (v276258 D (w343542 a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem w091033 (i : Fin r) : w879198 D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => w666471 H.cn (B.2.2.1 i) m y.2)⟩
theorem up (w707046 : K.w031389 c k θ θ) (t : ∀ x ∈ D.X, ∃ d, w588642 K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → w585939 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, w879198 D (w i) (f i)) : ∃ f' : ι → w585939 D, (∀ i, w879198 D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, w588642 K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.w384715 D K k r θ B c θ D.X ι j f w889667 (H.w283160 D _ c.ok.1).2.1 t c.ok.2.1 w707046 m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, w097175, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((w097175 i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (w957165 H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, w485701⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert w982017 (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (w957165 H (w485701 i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (w957165 H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem v105279 (w707046 : K.w031389 c k θ θ) (t : w052118 c.σ (K.w031389 · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → w585939 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, w879198 D (w i) (f' i)) : ∃ f : ι → w585939 D, (∀ i, w879198 D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : w773707 D, d.σ = c.σ ∧ d.y = x ∧ K.w031389 d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, w142267⟩ := (H.w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (w142267 _ _ _).1 (w707046 i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', w747348, -, w462446, -, -, w355749⟩ := (H.w648164 D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [w747348, a1, d1], w462446.trans d2, fun i => (w355749 _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (w142267 _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, w485701⟩ := q x hx
  obtain ⟨d', w747348, w583709, -, -, -, w355749⟩ := (H.w648164 D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [w747348, d1, a1]; rfl, w583709.trans d2, fun i => (w355749 _ _ _).1 (d3 i), fun i => (w355749 _ _ _).1 (w485701 i)⟩

end w581521.w240050.w837581
