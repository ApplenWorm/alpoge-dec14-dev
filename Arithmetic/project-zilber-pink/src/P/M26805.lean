import P.M54230
import P.M72960
import P.M58449

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w765502
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open w964983 (w379299)
variable {D : w063846} {K : w151962 D} {k r : ℕ} {θ θ' θ₁ : w295602 D.n ℝ → Fin r → ℂ} {f f' φ φ' : w585939 D} {c d : w773707 D} {g : w427199 D.n ℝ}
  {x x' : w295602 D.n ℝ} {S T : Set (w295602 D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem w375114 (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem v569708 {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem w037025 (a : v522024 D S) (b : v522024 D T) : v522024 D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem w889667 : v522024 D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem w640261 {s t : ℝ} (h : s ≤ t) : w283160 D x s ⊆ w283160 D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem w824296 (a : w379299 D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : v276258 D g k f =ᶠ[𝓝[D.X] x] v276258 D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.w825404 (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def v364617 : Prop := ∀ x ∈ S, ∃ d, w588642 K k θ θ' σ x d

variable (cn : w964983.w731612) (w648164 : w410158) (w040329 : w650551) (w979629 : w291498) (rk : w094337) (w384715 : w705571) (w925231 : w846882) (w583709 : w560928)
include cn in
theorem v745273 (a : w379299 D g) : EqOn (v276258 D g⁻¹ k (v276258 D g k f)) f D.X := fun y hy => by
  rw [w240050.K.w736954 cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, w240050.K.w944984 cn hy]
include cn in
theorem w439201 (B : w053045 3 k θ) (i : Fin r) : w879198 D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.w825404 · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (w240050.K.w692588 cn (w240050.K.w818455 cn h) y.2).1)⟩
include cn in
theorem w477889 (G : w427199 D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.w825404 G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : w295602 D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul w964983.P.w697890).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem w965329 (K : w151962 D) (B : w053045 3 k θ) {w : ℕ} (e : k ∣ w) (h : w879198 D w f) {a : w427199 D.n ℚ} (q : w872068 D a) : w879198 D w (v276258 D (w343542 a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include w384715 in
theorem lift (B : w053045 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → w585939 D) (o : v522024 D S) (t : ContractibleSpace S)
    (a : v364617 K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.w031389 c k θ θ') (h : ∀ i, k ∣ w i ∧ w879198 D (w i) (F i)) : ∃ F' : ι → w585939 D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, w588642 K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact w384715 D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include w648164
theorem w145165 (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((w648164 D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem w499379 (h : K.J d k f f') : w608761 D f' d.y' := ((w648164 D K d).2.2.2.1 k f f' h).2.1
theorem w560522 (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (w648164 D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((w145165 w648164 ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem w917840 (h : K.J d k f f') (o : v522024 D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (w145165 w648164 h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem w588642.v694194 (h : w588642 K k θ θ' σ x d) (o : v522024 D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : w588642 K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => w917840 w648164 (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem v364617.w499379 (a : v364617 K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, w608761 D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ w765502.w499379 w648164 (e.2.2 i)
include w979629 in
theorem w350971 (o : v522024 D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : v364617 K k θ θ' S σ) (b : v364617 K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (w979629 D _).2.2 _ _ o p (fun y u => ⟨a.w499379 w648164 i y u.1, b.w499379 w648164 i y u.2⟩) x m (e i) z
include rk in
theorem int (B : w053045 3 k θ) {j : ℕ} (h : w879198 D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', w588642 K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ w964983.P.w350410
  obtain ⟨C, c0, hC⟩ := w375114 _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((w648164 D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((w648164 D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn w040329
theorem v159054 (a : w379299 D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : w773707 D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (v276258 D g k f) (v276258 D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : w773707 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, w608761 D f (g *ᵥ x) → K.J e k (v276258 D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, w694113, w033666, w574061⟩ := (w648164 D K d).2.2.2.2.2.2.2.2.2 _ (w964983.G.w379299.c a) x m _ (t x m)
      refine ⟨e, e1, e2, w694113, fun k f h => (((w648164 D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨w694113 ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [w574061, one_pow, one_smul, w033666, w367446, (w040329 D K _ (w964983.G.w379299.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, w042049, w182631⟩ := u x m
  obtain ⟨q, w087246, w105579, w358612, w862949⟩ := u x' m'
  obtain ⟨q', s1, s2, w624511, -, -, w886459⟩ := (w648164 D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, w490815⟩ := (w648164 D K p).2.2.2.2.2.2.2.1 d (e.symm.trans w042049.symm)
  obtain ⟨w, w247127, w187560, w850106, -, -, -, w392929⟩ := (w648164 D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, w358612, v3, e'])
  exact ⟨w, by rw [w247127, v1, s1, p1, w087246]; rfl, by rw [w187560, v2, p2], by rw [w850106, w624511, w105579], fun k f f' h =>
    w392929 _ _ _ _ (w490815 _ _ _ _ (w182631 k f (e ▸ ((w648164 D K d).2.2.2.1 k f f' h).1)) h) ((w886459 _ _ _).1 (w862949 k f' (e' ▸ w499379 w648164 h)))⟩
theorem w069996 (a : w379299 D g) (d : w773707 D) : ∃ d' : w773707 D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (v276258 D g k f) f' → K.J d' k f (v276258 D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (v159054 cn w648164 w040329 ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => w560522 w648164 (e.2.2.2 k _ _ h) (v745273 cn a)⟩
theorem w721173 (a : w379299 D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : w608761 D (v276258 D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := v159054 (K := K) (d := d) cn w648164 w040329 a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact w499379 w648164 (t _ _ _ h)
include w979629 rk w384715 w925231 w583709
theorem v791119 (B : w053045 3 k θ) {ρ : ℝ} {𝒜 : Set (w427199 D.n ℚ)} (n : D.n < ρ) (w379032 : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.w031389 c k θ θ')
    (A : ∀ a ∈ 𝒜, w872068 D a ∧ w343542 a *ᵥ c.y' ∈ w283160 D c.y' ρ ∧ K.w031389 c k (w113903 D a k θ) (w113903 D a k θ')) (o : v364617 K k θ θ' (w283160 D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (w283160 D c.y' ρ) ∧ v364617 K k θ θ₂ (⋃ a ∈ 𝒜, (w343542 a).mulVec '' w283160 D c.y' ρ) c.σ := by
  have := w379032.to_subtype
  have p := c.ok.2.1
  obtain ⟨w802905, w538570, w179563, -, w413218, -⟩ := w583709 D _ p ρ
  have w425014 := fun a : 𝒜 => w240050.K.w011259 (A a a.2).1.1
  have op := fun a : 𝒜 => w583709 D _ ((w425014 a).2 _ p) ρ
  obtain ⟨φ, w143137, w864767⟩ := lift w384715 B (fun _ : 𝒜 × Fin r => k) (fun t => v276258 D (w343542 t.1.1) k (θ · t.2)) w802905 (w538570 n).2 o (w538570 n).1 j
    fun t => ⟨dvd_rfl, w965329 rk K B dvd_rfl (w439201 cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, v364617 K k θ (fun x i => v276258 D (w343542 a.1)⁻¹ k (φ (a, i)) x) (w283160 D (w343542 a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (w179563 _ (w425014 a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := w864767 y q
    obtain ⟨e, e1, -, e2, w694113⟩ := w069996 (K := K) cn w648164 w040329 (w425014 a) d
    exact ⟨e, e1.trans d1, e2, fun i => w694113 _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => w350971 w648164 w979629 (w037025 (op a).1 w802905) ((w925231 D _ ((w425014 a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (w824296 ((cn D).2.1 _ (w425014 a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (w425014 a).1.1, one_mulVec]
      exact (w145165 w648164 (w143137 (a, i))).1 ((A a a.2).2.2 i))).trans ((v745273 cn (w425014 a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (w413218 _ ((w425014 a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (w037025 (op a).1 w802905 _ ⟨pm a, (w538570 n).1⟩).2
  obtain ⟨ψ, e⟩ := v569708 fun a b : 𝒜 => w350971 w648164 w979629 (w037025 (op a).1 (op b).1) ((w925231 D _ ((w425014 a).2 _ p)).2.2.1 _ ((w425014 b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ w283160 D (w343542 (1 : w427199 D.n ℚ) *ᵥ c.y') ρ := by rwa [L.w261683, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (w179563 _ (w425014 ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => w588642.v694194 w648164 z (op _).1 this (e ⟨a, q⟩)

theorem w780557 : w024612 := fun D K k r θ B c θ' r₀ l 𝒜 n l1 w379032 one j A w321856 o => by
  have p := c.ok.2.1
  have w575353 : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left w575353.le (one_le_pow₀ l1.le)
  have op := fun ρ => (w583709 D _ p ρ).1
  have p0 := ((w583709 D _ p r₀).2.1 n).1
  have w425014 := fun a q => w240050.K.w011259 (A a q).1.1
  have w403562 : ∀ {θ₁}, EqOn θ₁ θ' (w283160 D c.y' r₀) → K.w031389 c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.w031389 c k (w113903 D a k θ) (w113903 D a k θ₁) := fun e =>
    ⟨(w588642.v694194 w648164 ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (w145165 w648164 ((A a q).2.2 i)).2 (w824296 (w425014 a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (w283160 D c.y' r₀) ∧ v364617 K k θ θ₁ (w283160 D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := v791119 cn w648164 w040329 w979629 rk w384715 w925231 w583709 B (n.trans_le (le m)) w379032 one (w403562 a).1
        (fun x q => ⟨(A x q).1, w640261 (le m) (A x q).2.1, (w403562 a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (w640261 (le m))).trans a, fun x q => v x (w321856 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := v569708 fun a b => w350971 w648164 w979629 (w037025 (op _) (op _)) (by
    have := (w925231 D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : w283160 D _ _ = w283160 D _ _ ∩ w283160 D _ _) ▸ this)
    (t2 a) (t2 b) ⟨w640261 (le a) p0, w640261 (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (w583709 D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ w283160 D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, w640261 (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le w575353.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ w575353.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : v364617 K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => w588642.v694194 w648164 u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (w283160 D c.y' r₀) := ((e 0).mono (w640261 (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (w343542 a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite w379032).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have w398963 := w965329 rk K B dvd_rfl (w439201 cn B i) (A a q).1
    obtain ⟨φ, w143137, w864767⟩ := lift w384715 B (fun _ : Unit => k) _ w889667 (w925231 D _ p).2.1 ok p (w403562 e0).1 fun _ => ⟨dvd_rfl, w398963⟩
    have := (w979629 D _).2.2 _ _ w889667 isPreconnected_connectedComponentIn (fun y z => ⟨(w864767 y z).elim fun d u => u.1.2.1 ▸ w499379 w648164 (u.2 ()),
      (ok _ ((w425014 a q).2 y z)).elim fun d u => w721173 cn w648164 w040329 (w425014 a q) z u.2.1 (u.2.2 i)⟩) _ p ((w145165 w648164 (w143137 ())).1 ((w403562 e0).2 a q i))
    obtain ⟨F, w085608, hF⟩ := int (K := K) (j := 1) w648164 rk B (by rw [mul_one]; exact w398963) c.σ
    obtain ⟨G, hG⟩ := w477889 cn ((w343542 a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := w864767 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, v276258, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (w240050.K.w692588 cn (w425014 a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, w915672⟩ := (w583709 D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((w979629 D _).2.1 y (w915672 z).1 (ok.w499379 w648164 i y (w915672 z).1)).1.mono fun _ z => (w915672 z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have w779923 : ∀ m : ℕ, ∀ y ∈ w283160 D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (w321856 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (w343542 a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(w979629 D _).1.2 (ok.w499379 w648164 i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((w779923 _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end w581521.w240050.w765502
