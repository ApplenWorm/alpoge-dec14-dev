import P.M05292
import P.M86607
import P.M73320
import P.M37438
import P.M59617
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix w559729 Polynomial
theorem w615411 (hW : w460388) (hI : w476069.w318497) (hC : w476069.w229560) (hF : w293723.w485081) (hT : w293723.w824206) : w966844 := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.w863239
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨w915672, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨w905775, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + w915672 + (s.s.N * w905775 + w905775), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (v511422 r.w857491.1.1))
  have ok : ∀ c, c < p → w476069.v364617 c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (w858303 pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have w269440 := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.w836620 := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have w183223 := h0 c0 le_rfl e.W (w858303 pp hp (by omega))
  have γ := (w183223.map e.W.subtype).tow161820
  have w800365 := ((w183223.map e.W.subtype).map (C : e.K →+* e.K[X])).tow161820
  let 𝒦 := w067719 Λ e.W.toSubring γ
  let 𝒢 := w067719 Λ ⊤ γ
  let ℒ := w067719 Λ (mapRingHom e.W.subtype).range w800365
  let σ := w204465 (n := e.s.N) e.σ.toRingHom
  let ι := w204465 (n := e.s.N) e.W.subtype
  let π := fun ν => w821791 e.H ν e.ϖ
  have w597129 : ∀ ν, σ (π ν) = π ν := w425567 e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, w270535 e.σ x⟩
  have w821985 : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (w270535 e.σ.symm x))
    (w498036 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (w785121 e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    w498036 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (w785121 e a).2⟩
  have w601798 : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => w498036 (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have w261321 : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => w498036 (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have w838504 : ∀ ν, π ν ∈ 𝒢 := fun ν => w476069.w202949 (A := ⊤) (w476069.w553200 ν (u := e.ϖ) trivial trivial)
  have w988597 : ∀ x ∈ 𝒦, ∃ y, w231902 e.H Λ y.1 ∧ ι y = x := fun x => w412881 (A' := e.W.toSubring) hι w183223.tow161820 fun a h => ⟨⟨a, h⟩, rfl⟩
  have w698452 : ∀ h, e.w698149 Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, w456038, j, w630743, E⟩
    obtain ⟨h, rfl⟩ := (γ.w667625 a).1
    obtain ⟨k, rfl⟩ := (γ.w667625 w456038).1
    obtain ⟨j, rfl⟩ := (γ.w667625 w630743).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, w456038, j, (w821985 j).1 w630743, rfl, w302872 E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.w696482 Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = w237790 p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b w747348 h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.w667625 a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (w423677 (w376899 e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (w838504 e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) w747348) (w601798 _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a w747348 => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, w456038, j, w630743, rfl, rfl⟩ := w698452 h a
    obtain ⟨g, g1, E⟩ := w988597 _ (inv_mem (mul_mem w630743 w456038))
    refine ⟨j⁻¹.1, 𝒦.inv_mem w630743, _, 𝒢.mul_mem a' (w261321 _ (inv_mem w630743)), ⟨_, g1, rfl⟩, (w423677 (σ := e.σ.toRingHom) (w376899 e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.w667625 w747348).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b w747348 h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, w747348, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := w698452 h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (w261321 _ k) (w838504 _)) (w601798 _ (w261321 _ j)))) (inv_mem (w601798 _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b w747348 _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b w747348 _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := w920545 (p := p) (N := N) hι w183223.w825663 (w667625 γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have w926895 : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, w456038, k₂, w475049, w465394⟩, -⟩ := h2 Λ _ e.W e.ϖ w269440 (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.w667625 w456038).1
  obtain ⟨k₂, rfl⟩ := (γ.w667625 w475049).1
  replace w465394 : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext w465394
  obtain ⟨μ', k₀, k, j, -, m₀, mk, w353001, E2⟩ := h3 Λ _ e.W e.ϖ w269440 (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (w858843 e.tow681938)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem w456038) (inv_mem g1), _, (w821985 _).2 w456038, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem w475049 (inv_mem g2), _, 𝒦.inv_mem ((w821985 _).2 w475049), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← w926895, w465394, map_mul, map_mul, w597129]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.w667625 m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.w667625 mk.1).1
  obtain ⟨j, rfl⟩ := (γ.w667625 w353001.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have w076561 : ∀ ν x, w293723.w564480 e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(w821985 _).1 a.1, (w821985 _).1 (by rw [map_mul, map_mul, map_inv, w597129]; exact a.2)⟩
  have w130284 : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (w427199 e.s.N e.K[X])ˣ, w933418 w905775 U.1 ∧ w204465 (evalRingHom 0) U = x ∧
      w204465 (evalRingHom 1) U ∈ w056723 e.K e.s.N ∧ U ∈ ℒ ∧ (w204465 C (π ν))⁻¹ * U * w204465 C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, w780697, w991243, u4, w801816⟩ := h4 Λ _ e.W e.ϖ w269440.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (w800365.w667625 u4).1
    exact ⟨U, u1, Units.ext w780697, w476069.w358790 w991243, u4, by rw [w747123]; exact w801816⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := w076561 _ _ mk
  replace w353001 := w076561 _ _ w353001
  obtain ⟨U, u1, w780697, w991243, u4⟩ := w130284 ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem w353001.1 m₀.1), by convert inv_mem (mul_mem w353001.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, w490815⟩ := w130284 _ _ mk
  have w068440 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => w782950 ν μ _
  rw [w068440] at mk w490815
  obtain ⟨α, α', β, β', G, G', w087246, w105579, w358612, w862949, w343697, w330112, w622047, w092675, w098008⟩ := v537254 hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (w858843 e.tow681938 i); omega)).1 hp) (w376899 e) (w066322 r.w857491.1.2.2.1 r.w857491.1.2.2.2)
    (w231902 e.H Λ) 𝒦 (w056723 e.K e.s.N) ℒ (fun x a => (w988597 x a).imp fun _ a => a.2)
    (fun x a => (w412881 (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (w183223.map C).tow161820 (fun _ a => a) a).imp fun _ a => ⟨w179757 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => w498036 (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => w498036 (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) w800365.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) w821985 w536157
    hγ ⟨w597129 _, w597129 _, w597129 _⟩ (by rw [← w068440, add_comm, w068440]) ⟨g1, w456038, w475049⟩ m₀ mk w353001 u4 w490815 ⟨⟨_, rfl⟩, ⟨_, rfl⟩, w991243, v3⟩ w465394 w926895 (Units.ext E2) w780697 v2 u1 v1
    (w449680 (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* w413510 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, w934084 hι hσ (w376899 e) hγ (by simp) w926895⟩,
    ⟨_, α, α', β, β', rfl, w087246, w105579, w358612, w862949, w343697, rfl⟩, w330112, w622047⟩, fun i j => w690429.1 ((w092675 i j).mono ?_), fun i j => w690429.1 ((w098008 i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * w905775)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end w581521.w380013.w256058
