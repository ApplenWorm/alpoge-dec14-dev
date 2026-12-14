import P.M27302
import P.M97574
import P.M87860
import P.M89450
import P.M91796

section

open w403962.v227629 w403962.w730371 w403962.w730781
namespace w595962

open Filter Topology MvPolynomial

theorem w241006 {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have w118672 {P Q : D → E} {w} (w593578 : ContinuousAt P w) (w430135 : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (w593578.sub w430135).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P w656684 hP using lift
  have w305471 (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(w656684 w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact w118672 (w656684 z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (w656684 w).fderiv.differentiableAt.congr_of_eventuallyEq (w305471 w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (w118672 (w656684 w).continuousAt ((w656684 _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((w656684 w).eventually_analyticAt.and (w305471 w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : w456366 →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem w225139 (h : w208862 e Λ f) {z z' w : Fin g →
    ℂ} (a : w346392 f σ z w) : w346392 f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := w759781 h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem w511541 (h : w208862 e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (w512847 : ∀ w, w346392 f σ (Z w) w)
    (hW : ∀ z, w346392 f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.w835764 h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have w506766 : Differentiable ℂ F := differentiable_pi.2 fun i => w825074 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have w020604 : AnalyticAt ℂ F y :=
    w261537 isOpen_univ w506766.differentiableOn y trivial
  choose c hc using w512847
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (w139998 _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (w005088 d fun j =>
      w759781 h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, w656684, -, -, w667821⟩ :=
    w100347.w196662 ⟨h.diff, h.ne, h.w729444, h.inj, h.w115587⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at w656684 w667821
  refine ⟨P ∘ F, w656684.comp w020604, ?_⟩
  filter_upwards [w020604.continuousAt.eventually w667821, w020604.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem w805960 (h : w208862 e Λ f) (w995028 : ∀ z, ∃ w,
    w346392 f σ z w) (w069986 : ∀ w, ∃ z, w346392 f σ z w)
    (origin : w346392 f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, w242698 f σ φ := by
  refine w529396 h w995028 (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using w995028
  choose Z w512847 using w069986
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : w346392 f σ z (x 0))
    (a' : w346392 f σ z' (x 1)) :
      w346392 f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine w746765 h ((w225139 h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((w225139 h (w512847 _)).1 a) ((w225139 h (w512847 _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.w115587
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := w241006 (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (w100347.v959405 ⟨h.diff, h.ne, h.w729444, h.inj, h.w115587⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v w573381 => (law (x + v) ((w746765 h (w512847 _)).2 (by
      simpa using w573381 0 trivial))
      ((w746765 h (w512847 _)).2 (by
        simpa using w573381 1 trivial))).1 (hW _)) (w511541 h w512847 hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w730781
namespace w595962

theorem w847612 (K : w158202) [NumberField K] {e : w687479 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : w100347 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, v760179 e y (f z))
    (w050415 : ∀ σ : w523151 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : w440208 K) (F : w683817 A e g) (c : w874488 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, v760179 e y (f z) → ∃ P,
        w511088.w560990 A e rfl P = F.exp (T z)) ∧
        (∀ (P : w620177 A) y z, w511088.w560990 A e rfl P = F.exp (T z) →
          (c.w375031 P.v036027 y ↔ v760179 e y (f z))) ∧
        ∀ (P : w620177 A) (y : Fin m → w687479) (s : w115993 K),
          c.w375031 P.v036027 y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : w208862 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.w701717 K fun σ hσ => by
    let τ : w523151 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine w805960 tor (w050415 τ).2 (fun w => ?_) (w050415 τ).1
    obtain ⟨z, a, q⟩ := (w050415 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (w759781 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : w752377 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.w298663 tor).trans (by simp)
  obtain ⟨F⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.w740060 tor (w := F.exp) ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.w511621 P.v036027 y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.w875561 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).w690989.1 (w150003.w511621.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      w150003.w511621.v478784 c (algebraMap K w687479) e (P := (u z).w361092)
      ((hu.co z).w690989.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      w446669 B e ((w765524.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.w511621 (s • P).v036027 fun i => s.1 (y i) :=
      w150003.w511621.map c (s.1 : w687479 →+* w687479) k
    refine ⟨fun q i j => ?_, fun q => w150003.w511621.ext c (P := (s • P).w361092)
      (Q := P.w361092) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.w690989.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.w690989.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end w595962

end

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField IntermediateField

def w557413 (n : ℕ) (u : w687479) (v : Set w687479) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def w667936 (n : ℕ) {g : ℕ} (y : v892385 (Fin g) 8 → w687479) : Prop :=
  ∀ a b : v892385 (Fin g) 8,
    w557413 n (y a) (y '' {b' | ∃ t, w881019 b' = w881019 b + 2 • t})

def w992508 (n : ℕ) (z : w687479) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (γ : RingAut w687479),
  n < p → w762857 ι 1 γ → γ z = z

def v322236 {g N M s : ℕ} (w : v892385 (Fin g) s → v892385 (Fin g) N → w687479) : Prop :=
  ∃ (e : w687479 →+* ℂ) (Ω : _) (κ : ℂ),
  w021954 Ω ∧ κ ≠ 0 ∧ ∀ l b, v779970 N Ω (v422919 M (w881019 l)) b = κ * e (w l b)

structure w838412 (g k m : ℕ) where
  classes : Set (v892385 (Fin g) k)
  table : v892385 (Fin g) (16 * k * w019135 g k) → v892385 (Fin g) (16 * k) → w687479
  w071700 : v892385 (Fin g) 8 → w687479
  value : Fin m → v892385 (Fin g) (16 * k * w019135 g k) → w687479
  origin : Fin m → w687479
  w382262 : List ((Fin (w100696 g (16 * k)) → Fin m) → w687479)

namespace w838412

variable {g k m : ℕ} (c : w838412 g k m)

def w779492 (b : v892385 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (w881019 b).1 ⬝ᵥ (w881019 a).2 - (w881019 b).2 ⬝ᵥ
    (w881019 a).1

structure v225906 (K : w158202) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, w881019 a = 0
  w551539 : v322236 (M := w019135 g k) c.table
  w223354 : Submodule.span w687479 (Set.range c.value) = Submodule.span w687479 ((fun b l =>
    c.table l b) '' {b | c.w779492 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span w687479 {Q | Q ∈ c.w382262}
  w129731 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.w382262, ∀ μ, Q μ ∈ K
  zero : ∀ l, w881019 l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', w881019 b' = (2 * k) • w881019 b → c.table l b' = c.w071700 b
  w442916 : w667936 n c.w071700
  w595605 : ∀ l, ∀ a ∈ c.classes, ∀ t,
    w881019 l = (4 * w019135 g k) • (w881019 a + k • t) →
    ∀ i j, w992508 n (c.value i l / c.value j l)

def v721114 (H : ℕ) : Prop :=
  k + m + c.w382262.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.w382262, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def w012522 {K : w158202} (A : w440208 K) : Prop :=
  ∃ ch : w874488 A.X (Fin m), ch.w375031 (0 : w620177 A).v036027 c.origin ∧
  ∀ y : Fin m → w687479, (∃ P : w620177 A, ch.w375031 P.v036027 y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end w838412

def w299474 : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (e : w687479 →+* ℂ) g
  (F : w683817 A e g) Ω k n
  (y : v892385 (Fin g) 8 → w687479), 2 ≤ n → k ≠ 0 → w041200 F.exp.ker Ω k →
    v760179 e y (w071700 8 Ω) →
  (w205631 g n A ↔ w667936 n y ∧
    ∀ (w : w745039 K) (E : w758628 w) (s : w115993 K) (P : w620177 A), n < E.p →
    w762857 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def w176208 : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : v748001 g k C Γ) F, X.v907411 F →
  F ∈ Submodule.span ℂ (Set.range X.v414582)

def w030554 : Prop := ∀ (L : w158202) [NumberField L] (n : ℕ),
  (∀ z ∈ L, w992508 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end w595962

end
