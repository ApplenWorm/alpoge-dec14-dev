import P.M79934
import P.M12715

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace w581521.w704916.w732522
open Matrix Filter Topology Complex w156622
open w240050 (w151962 w608761 w367446)
open w964983 (w379299)
open w964983.P (w887782)
variable {D : w063846} (K : w151962 D) (h : w947202) {g : w427199 D.n ℝ} {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}

theorem w731153 (a : w379299 D g) : N.v298013 D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.w963047, L.w963047, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.w758509, L.w758509, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [v337716, c], ← L.w801708, L.w108612, L.w108612]
  exact congrArg _ this⟩
section
include K h
theorem w864723 (a : w379299 D g) (f : w295602 D.n ℝ → ℂ) (hy : y ∈ D.X) : w367446 D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [w367446, pow_zero, div_one, (h.w040329 D K _ (w731153 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem w040329 (a : w379299 D g) (m : f ∈ D.w414667) (hy : y ∈ D.X) : w608761 D (w367446 D (g.map ofReal) 0 f) y ∧
    ∀ x, K.w614456 0 x (w367446 D (g.map ofReal) 0 f) y = w367446 D (g.map ofReal) 0 (K.w614456 0 (g.map ofReal *ᵥ x) f) y :=
  (h.w040329 D K _ (w731153 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (w499379 h m (a.2 y hy))
theorem w903219 (a : w379299 D g) (m : f ∈ D.w414667) : w367446 D (g.map ofReal) 0 f ∈ D.w414667 := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (w040329 K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [w864723 K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem w108308 (a : w379299 D g) (F : R D) (p : D.X) : w367446 D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (w864723 K h a _ p.2).trans (v456568 F ⟨_, a.2 _ p.2⟩)
end
def v504839 (a : w379299 D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (w183966 D).2 ⟨_, w903219 K h a (w209072 F), funext (w108308 K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def w855738 (a : w379299 D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (v504839 K h a) (v504839 K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => w906786 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => w906786 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem w737968 (a : w379299 D g) (x : w295602 D.n ℂ) (F : R D) : w577489 K h x (w855738 K h a F) = w855738 K h a (w577489 K h (g.map ofReal *ᵥ x) F) :=
  w906786 fun p => (w826323 h x _ (w903219 K h a (w209072 F)) (w108308 K h a F) p).trans ((w421005 (w903219 K h a (w209072 F)) x p.2).symm.trans
    (((w040329 K h a (w209072 F) p.2).2 x).trans (w864723 K h a _ p.2)))
include h in
theorem w407710 (w : Fin K.N → ℂ) (y : w295602 D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.w393737 D K).2.1 (1, K.cd y)).2 w)
def w248530 {A : Type} [CommRing A] [Algebra ℂ A] (x : w295602 D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem w304408 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : w295602 D.n ℂ) (v : Fin K.N → A) (q) :
    φ (w248530 K x v q) = w248530 K x (φ ∘ v) q := by
  simp only [w248530, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem w821898 (x : w295602 D.n ℂ) (q : Fin K.N) (p : D.X) : (w577489 K h x (w909415 K q)).1 p = W K x p.1 q := by
  have e : w344057 K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (w404326 p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (w826323 h x _ (w370425 K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem v584265 {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (w573381 : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := w304044 a
  have p := hu a (ι G)
  have q := w573381 a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (w726514 n)) (add_left_cancel p).symm
theorem pull (a : w379299 D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, v932159 K h x (π b) = π (v932159 K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ v129527 D y ↔ b ∈ v129527 D (g *ᵥ y)) ∧ (π b ∈ v129527 D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (w855738 K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (w855738 K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => v584265 (u := fun b => v932159 K h x (π b)) (v := fun b => π (v932159 K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, w697869, w697869, e, w737968]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, v208099 y (π b) (w855738 K h a F) (w855738 K h a G) ↔ v208099 (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ v129527 D y → ∃ F G, v208099 (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (w855738 K h a).surjective F
    obtain ⟨G, rfl⟩ := (w855738 K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); w228450 ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (v994837 ((r F G).2 w)).trans (v994837 w).symm⟩
include K h in
theorem w676138 (N k : ℕ) (w314287 : 0 < N) (w447294 : 3 ∣ N) (w450000 : 0 < k) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ v129527 D y)
    (i : ∀ γ ∈ D.w499190 N, ∀ x ∈ D.X, a ∈ v129527 D x → a ∈ v129527 D (v089970 γ x) → val (v089970 γ x) a = val x a) : ∃ j f g, D.w387038 N (k * j) f ∧
      D.w387038 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ v129527 D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have w400965 := w550146 r.2.1
  have inv : ∀ (γ : D.w499190 N) x (hx : x ∈ D.X), lift F (v089970 γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (v089970 γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.w229411 D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero w400965 ((map_ne_zero_iff _ (w855738 K h c).injective).2 w400965)) (a := w855738 K h c F * G)
      (c := F * w855738 K h c G) (w906786 fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : v208099 p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : v208099 (v089970 γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((v994837 r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (w228450 r₁) (w228450 r₂)).trans (v994837 r₁)))))
    rw [v456568 F ⟨v089970 γ.1 x, c.2 _ hx⟩, v456568 G ⟨v089970 γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, w603763⟩ := h.w603763 D N w314287 w447294 y hy
  obtain ⟨E, e, -⟩ := w603763 _ (w209072 F)
  obtain ⟨E', e', t, -⟩ := w603763 _ (w209072 G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' w450000).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((v456568 G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := w906786 fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (w979494 D ⟨x, hx⟩) (v629579 r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (w726514 w400965) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [v994837 r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem w107538 {a : M D} {F G : R D} (r : v208099 y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (v932159 K h (K.B *ᵥ w) a) := by
  have w506766 := w186131 (K := K) (w209072 F) r.1
  have w327731 := w186131 (K := K) (w209072 G) r.1
  have e : ∀ F : R D, w344057 K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (w378075 r.1).trans (v456568 F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] w344057 K (lift F) * (·⁻¹) ∘ w344057 K (lift G) := by
    filter_upwards [w327731.continuousAt.eventually_ne n, K.op.1.mem_nhds (w404326 r.1)] with u z hu
    have l := fun F : R D => v456568 F ⟨_, (K.bij.1 u hu).1⟩
    exact (v994837 ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (w506766.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ w327731.hasFDerivAt)).fderiv, v994837 (w926662 h _ r)]
  simp only [map_sub, map_mul, w433548, w105898, w407710 K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem v157470 (x : w295602 D.n ℂ) (a : M D) : v932159 K h x a = ∑ q, v932159 K h x (ι (w909415 K q)) * v932159 K h (K.Bᵀ q) a :=
  v584265 (u := v932159 K h x) (v := fun a => ∑ q, v932159 K h x (ι (w909415 K q)) * v932159 K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [w697869, ← map_mul, ← map_sum]
    refine congrArg _ (w906786 fun p => ?_)
    rw [← w433548 p (∑ _, _), map_sum, w105898, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, w433548, w433548, w821898, w105898, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, w407710 K h,
      map_smul, smul_eq_mul]) a
theorem w139685 (x : w295602 D.n ℂ) (q : Fin K.N) : v932159 K h x (ι (w909415 K q)) = w248530 K x (fun q => ι (w909415 K q)) q := by
  rw [w697869, show w577489 K h x (w909415 K q) = w248530 K x (w909415 K) q from w906786 fun p => (w821898 K h x q p).trans (Eq.trans (by
    rw [W, w063846.e2, L.w846479, neg_sq, ← sub_eq_add_neg]; rfl) (w304408 K (w979494 D p) x (w909415 K) q).symm)]
  exact w304408 K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (w909415 K) q
omit [IsDomain (R D)]
theorem w653202 (it : w240050.w291498) (w393737 : w240050.w950512) (w040329 : w240050.w650551) (cn : w964983.w731612) (w603763 : w964983.w418758) : w704916.w156622 := fun D K =>
  have h : w947202 := ⟨it, w393737, w040329, cn, w603763⟩
  have : IsDomain (R D) := w156622.v202846 h
  ⟨{ M := M D, O := v129527 D, val := val, ξ := v932159 K h, v := fun q => ι (w909415 K q), w059037 := w122570 h, ch := v157470 K h
     w139685 := fun x => funext fun q => (w139685 K h x q).trans (by rw [w248530, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, w661328 hy, w604585 hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨w468747 r, fun x => w228450 (w926662 h x r), (w905297 K r).mono fun _ ⟨_, e, _⟩ => w228450 e, w004098 h K r, v340681 h K r, w107538 K h r⟩⟩
     pull := fun _ => pull K h, w972899 := fun f a g b => w994837 f g a b, w676138 := w676138 K h }⟩
end w581521.w704916.w732522
