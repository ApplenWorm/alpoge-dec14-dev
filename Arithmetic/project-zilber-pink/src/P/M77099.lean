import P.M79516
import P.M22265
import P.M98117

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.M
open MvPowerSeries w581521.w380013 w581521.w380013.w442963 w581521.w380013.w559729 w581521.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : w063846} {w915899 : D.v410370} {s : w681938} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : w933418.w132440 w915899 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* w413510 σ} {Y Y' G : w427199 s.s.N (w413510 σ)}
theorem w113447 {B : Type} [CommRing B] (j : ℂ →+* B) : w161820 s.H s.μ B :=
  w161820.map (A := ℚ) ⟨s.hH.1.w825663.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem w143110 (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : w427199 n B}
theorem w723303 (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem w925014 {v : w295602 s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  w158843 v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem w765755 (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (w165267 σ ℂ).matrix _ := fun i j =>
  w424625.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem w189104 : (1 : w427199 s.s.N (w413510 σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def w363707 (δ : Derivation ℂ (w413510 σ) (w413510 σ)) (ψ : g.R →+* w413510 σ) (Y : w427199 s.s.N (w413510 σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem w275220 (h : ∀ i, w363707 g (pderiv i) ψ Y) {η : w413510 σ →+* w413510 τ} (l : w024037 η) (δ : Derivation ℂ (w413510 τ) (w413510 τ)) :
    w363707 g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.v113546 δ _
  unfold w363707 at h ⊢
  simp only [this, h, Matrix.map_mul, ← w600122, ← smul_mul_assoc, ← w758509, ← Finset.sum_mul, ← w963047]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.v113546 δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem w003374 (h : ∀ i, w363707 g (pderiv i) ψ Y) (δ : Derivation ℂ (w413510 σ) (w413510 σ)) : w363707 g δ ψ Y :=
  w275220 h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem w396682 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ w165267 σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ w165267 σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ w165267 σ ℂ ^ k :=
  w294663 g.w368920 (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem w938564 (w450000 : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ w165267 σ ℂ ^ k) (w223984 : Y.map constantCoeff = 1) (y : Y - Y' ∈ (w165267 σ ℂ ^ k).matrix _)
    (e : w363707 g (w664255 σ) ψ Y) (e' : w363707 g (w664255 σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (w165267 σ ℂ ^ (k + 1)).matrix _ := by
  unfold w363707 at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ w165267 σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, w664255 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ w165267 σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (w648803 _)
  have c : ∀ c, ((∑ j, w664255 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, w664255 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : w413510 σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ w165267 σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (w533074 (h (g.t j))))
      (w657277 (w648803 (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (w664255 σ) - (k : w413510 σ) • (Y - Y') ∈ (w165267 σ ℂ ^ (k + 1)).matrix _ := fun i j => w533074 (y i j)
  have a' := w723303 (w925014 a) (w765755 (w223984.trans w189104.symm))
  have b' := w723303 (w925014 b) y
  have c' := w723303 (I' := ⊤) (Q := Y) (w925014 c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, w550753, w550753, w758509] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* w413510 σ) k ▸ (Nat.cast_ne_zero.2 w450000).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : w413510 σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem v791119 (w450000 : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ w165267 σ ℂ ^ k) (w223984 : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (w165267 σ ℂ ^ k).matrix _) (e : w363707 g (w664255 σ) ψ Y) (e' : w363707 g (w664255 σ) ψ' Y')
    (f : w925180 s.H s.μ ((Y - Y').map (mk (w165267 σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ w165267 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (w165267 σ ℂ ^ (k + 1)).matrix _ := by
  have a := w938564 w450000 h w223984 y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← w600122] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.w076561).map ((mk (w165267 σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ w165267 σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (w113447 ((mk _).comp C)).w743629 (w801746.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := w143110 i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨w396682 o (fun r => Ideal.pow_le_self w450000 (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (w925014 fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem v584265 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : w363707 g (w664255 σ) ψ Y) (e' : w363707 g (w664255 σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : w925180 s.H s.μ (Y * G)) (f' : w925180 s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ w165267 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (w165267 σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => w424625.2 (by rw [map_sub, h, sub_self]), w765755 (y.trans y'.symm)⟩
    | succ k ih =>
      refine v791119 k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := w723303 ih.2 (w765755 (w189104.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (v750018 w619158 fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem w688609 {W : w295602 s.s.N (w413510 σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(w113447 (s := s) C).w477719, show constantCoeff ∘ W = 0 from funext h]; simp [ex, w611040]
theorem w068744 : w940771 := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  v584265 (σ := Unit) o h y y' (w003374 (fun _ => e) _) (w003374 (fun _ => e') _)
    (w688609 fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def w964983 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : w964983 →+* ℂ := (Pi.evalRingHom _ z).comp w964983.subtype
def v015092 : ℂ →+* w964983 := (Pi.constRingHom ℂ ℂ).codRestrict w964983 fun _ => analyticAt_const
def v696560 (a : w964983) : w964983 := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def w744651 : w964983 →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem w500925 (a : w964983) (n : ℕ) : PowerSeries.coeff n (w744651 a) = iteratedDeriv n a.1 0 / n.factorial := by simp [w744651]
theorem w738698 {a b : w964983} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : w744651 a = w744651 b := PowerSeries.ext fun n => by
  rw [w500925, w500925, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem w623765 (a : w964983) : w744651 (v696560 a) = PowerSeries.derivative (w744651 a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, w500925, w500925, iteratedDeriv_succ', Nat.factorial_succ, v696560]; push_cast; field_simp
theorem w452243 (a : w964983) : PowerSeries.constantCoeff (w744651 a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w500925]; simp [ev]
theorem w433296 (c : ℂ) : w744651 (v015092 c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← w623765, show v696560 (v015092 c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (w452243 _)
def T : w964983 →+* PowerSeries ℂ where
  __ := w744651
  map_one' := w433296 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (w744651 (a * b)) = PowerSeries.coeff n (w744651 a * w744651 b) by
    induction n generalizing a b with
    | zero => simp [w452243]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← w623765, Derivation.leibniz, ← w623765, ← w623765,
        w738698 (b := a * v696560 b + b * v696560 a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem v278325 {a b : w964983} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (w500925 (a - b) n).symm.trans (by
    rw [show w744651 (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, w738698⟩
theorem w244862 (c : ℂ) : T (v015092 c) = PowerSeries.C c := w433296 c
def w470140 : w964983 := ⟨id, analyticAt_id⟩
theorem w768018 : T w470140 = PowerSeries.X := PowerSeries.derivative.ext ((w623765 w470140).symm.trans (by
  rw [show v696560 w470140 = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((w452243 _).trans PowerSeries.constantCoeff_X.symm)
theorem w587845 {φ S} (h : w169058 φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (w500925 _ n).trans (h.2 n).symm
theorem w562970 {φ} {a : w964983} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : w169058 φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (w500925 a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : w295602 D.n ℝ} {E : w196953 s D} {w : ℂ → w295602 D.n ℝ} {Z : w295602 s.s.N ℂ}
theorem w106151 : v071449 s E 0 y ↔ y ∈ D.X ∧ w933418.Frame s.s y E := by simp [v071449, ex, w611040]
theorem w009536 (h : g.w662836 x y E) : v071449 s E 0 y := w106151.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem w724622 (h : g.w662836 x y E) : w915899.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = w810138.F.v343061 (w915899.θ 3) g.i y j :=
  have n : w915899.θ 3 y g.i ≠ 0 := fun z => (w915899.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem w569985 (h : v071449 s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((w106151.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem w426225 {B : Type} [CommRing B] (j : ℂ →+* B) {Z : w295602 s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(w113447 (s := s) j).v224196, one_smul]
  rw [ex, ex, w846479, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem w565982 (h : g.w662836 x y E) (w579066 : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (w464246 : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → w196953 s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.w662836 (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [w611040] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and w464246.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.w513605 x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, w579066] using n⟩ (by rw [mul_zero, w579066])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, w758509, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem w673130 (w387437 : w314186) : w605767 := fun D w915899 s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := w387437 D s E y (w009536 h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := w565982 h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := w569985 (w009536 h)
  let Ξ : g.R →+* w964983 := (RingHom.pi ξ).codRestrict w964983 fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : w427199 s.s.N w964983 := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => w452243 _, fun c => (v278325.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (w244862 _), ⟨Y.map T, (Matrix.ext fun i j => w452243 _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (w623765 _).symm.trans ?_⟩, fun j => w562970 (a.mono fun z k => (w724622 k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => w470140 * v015092 (Z i) from funext fun i => by simp [w768018, w244862],
      ← (w113447 (s := s) v015092).w477719, ← Matrix.map_mul]
    refine (v278325.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (w387437 D s _ _ (w106151.2 k.2)).2.2.1 _ (w009536 k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (w113447 (s := s) v015092).w477719, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => w470140 * v015092 (Z i)) = z • Z from rfl, w426225 (.id ℂ) (by
        rw [w758509, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (w738698 (b := (ad s.H.L w964983 (∑ j, v696560 (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← w600122, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← w600122]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (w623765 _)

end w581521.w438664.M
