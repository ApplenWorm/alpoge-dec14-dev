import P.M35247
import P.M80259
import P.M81082
import P.M42333
import P.M71608
import P.M98786
import P.M77839

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w909151
open w581521 w581521.w063846 MvPolynomial Matrix w581521.W.w438850 w581521.w632733.A w581521.w632733.K w581521.w926680.w386578 w581521.w964983.P Filter Topology
open W (Int v658437 v426578)
open w926680.U (w447429 w830165)
theorem w425870 : w446624 := by
  intro e Δ A κ _ Y z V w403806 hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (w682062 Y 1 z) := w515554 w403806 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.w536022.w267802 (Y := Y) (z := z) hd
  refine w401284.1 ((w400578 hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.v892529 (v424999 a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, w097175, w269440⟩ := v182749 hd _ ((w390991 (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (w999481 _)).2 (by
    simp only [w547439]; exact ind)) 1 (L (w120991 a b)) (fun o => by rw [w612158]; exact w999481 _ o) nn
  have hH := w516044 (w120991 a b) (show H.IsHomogeneous n by simpa only [w612158, mul_one, IsHomogeneous] using w097175.hom)
  obtain ⟨w, w247127, w187560⟩ := up (L (w120991 a b)) (fun T t s => nn T t fun j => s (some j)) (v424999 (w120991 a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (w269440 F).1 hF
    rw [map_mul, ← w115095, hx n n1 _ hH ((w400578 hH).1 ((w269440 H).2 dvd_rfl)), zero_mul]
  simp only [w547439] at w187560
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨w247127, funext fun j => w187560 (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (w187560 none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem w272013 {u : A → Option κ → ℂ} [IsDomain (w682062 Y (w788783 k) u)] (all : ∀ T, w056596 T → (∀ i, w284578 Y (w788783 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, w284578 Y (w788783 k) u (rename some R) ≠ 0 → ∃ x ∈ w915899 Y (w788783 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ w065886 Y (w788783 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, w284578 Y (w788783 k) u (rename some Q) ≠ 0 ∧
        w284578 Y (w788783 k) u (X none) * w284578 Y (w788783 k) u (rename some Q) = w284578 Y (w788783 k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = w284578 Y (w788783 k) u := ⟨_, rfl⟩
  have w592866 : Function.Surjective Φ.toRingHom := hΦ ▸ w549769
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ w915899 Y (w788783 k) u, eval x P = 0 := fun P => hΦ ▸ w392670
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (w682062 Y (w788783 k) u) := ⟨w240441 _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (w682062 Y (w788783 k) u) := .of_surjective Φ w592866
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (w682062 Y (w788783 k) u)
  haveI : Module.Finite S (w682062 Y (w788783 k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, w575353, H⟩ := w447429 S (w682062 Y (w788783 k) u)
  obtain ⟨x, x1, w838305, w145165⟩ := pt R (by rw [← hΦ]; exact fun z => w575353 (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w682062 Y (w788783 k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective w592866
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne w838305) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have w694113 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := w145165 (fun o => ψ' (Φ (X o))) (fun P z => by rw [← w694113, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (w592866.forall.2 fun P => (w694113 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem w972899 {u : A → Option κ → ℂ} [IsDomain (w682062 Y (w788783 k) u)] (all : ∀ T, w056596 T → (∀ i, w284578 Y (w788783 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, w284578 Y (w788783 k) u (rename some R) ≠ 0 → ∃ x ∈ w915899 Y (w788783 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ w065886 Y (w788783 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := w272013 all pt
  have w057762 := w830165 (Y := Y) (w := w788783 k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, w297871, map_sub, map_mul, sub_eq_zero, w057762, w057762] at e
  rw [Ne, w297871, w057762] at q0
  obtain ⟨i, -, y, hy⟩ := w249711 Y 1 (u · ∘ some) Q q0
  rw [w287206] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, w356566 Y (w788783 k) u (j := k) (isWeightedHomogeneous_X ℂ (w788783 k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, w287206, w287206] at this
omit [Fintype κ] in
theorem w961090 {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (w592866 : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, w056596 T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (w240441 _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := w592866 q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem w495695 {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, w042049⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact w516044 _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (w115095 _ _))).trans (w042049 y m)
theorem w681966 (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, w042049⟩ := h
  obtain ⟨C, c⟩ := w632733.V.v832321 P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.w933133.w269974 (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (w042049 y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem w110703 {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine w569026.w725121.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [w615984 (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : w063846} {M w r j d δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {f g : w295602 D.n ℝ → ℂ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ}
variable (D M w z) in
structure w413510 : Prop where
  m0 : 0 < M
  w894543 : 3 ∣ M
  w579066 : 0 < w
  w357546 : ∀ i, D.w387038 M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  w236842 : ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, w810138.w478944 (z x) (z x') → ∃ γ ∈ D.w499190 M, x' = v089970 γ x
theorem w413510.ev (S : w413510 D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.w387038 M (w * j) fun y => eval (z y) P := by
  exact w001615 (wt := 1) (by simpa using S.w357546) h
theorem w413510.w419095 (S : w413510 D M w z) (hf : D.w387038 M (w * j) f) : w632733.K.w886607 M w z (w788783 j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.w357546 _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : w688233 D β cd)
include c
theorem w972962 {a b : w295602 D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.w750543 g) (w586492 : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, w838305⟩ := w586492
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : w295602 D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (w632733.v749107 D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => w838305 ?_
  rw [← (c.inv x x1).2]
  refine (c.w464246 hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.w321856.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem w413510.w676138 (S : w413510 D M w z) (cn : w964983.w731612) (w092225 : w964983.w388141) (w344810 : w569026.w624149) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (w438711 : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.w387038 M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := w681966 h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev w438711
  have w684624 : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.v046139 (S.w357546 i).1.1).norm.pow d)
  obtain ⟨q, w087246, w105579⟩ := w344810 _ _ _ _ c.op c.w321856.isPreconnected (c.w499379.1 a.1.1) (c.w499379.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((w684624.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (w972962 c (c.v046139 a.1.1).norm (w684624.mul (c.v046139 b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using w105579 _ (c.inv y m).1
  have ho : D.w750543 fun y => q (cd y) := c.w499379.2 (w087246.congr fun v m => by rw [(c.mem v m).2])
  have w457948 : (fun y => q (cd y)) ∈ D.w414667 := by
    choose K k hk using fun i => (S.w357546 i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (w972962 c (c.v046139 ho).norm w684624 b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨w457948, fun γ m y x => ?_⟩, e⟩
  have w109143 := w926680.w794653.v905798 ((w569026.w725121.w441847 S.m0 S.w894543).1 m)
  refine (div_eq_iff (pow_ne_zero _ (w733844 cn w109143 x).1)).1 (sub_eq_zero.1 ((c.w979629 ((w902096 D).sub_mem (((w092225 D).2.2 γ (w * d) _ w109143).1 w457948) w457948).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have w271445 := (w733844 cn w109143 x).1
  have e1 := e _ (w893910 w109143 x)
  rw [show eval _ R = D.w825404 (w964983.v930430 D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.w825404 (w964983.v930430 D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, w964983.v276258]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ w271445) e1)
omit c in
theorem w151322 {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (w419095 : w632733.K.w886607 M w z (w788783 j) u some) (w579066 : 0 < w)
    (it : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f z) (w089370 : ∀ i, D.w387038 M k (θ · i)) (T) (t : w056596 T)
    (s : ∀ i, w284578 D.X (Sum.elim (fun o => w * w788783 j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have w482496 := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * w788783 j o) fun _ : Fin r' => k)
  have x1 := fun i => w482496 (.inl (some i))
  simp only [Sum.elim_inl, w419095.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine w866055 (a := w) (k := w788783 j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := w482496 (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, w419095.eq]
      exact it _ _ (w419095.w357546 o)
  | inr i =>
    refine w682731 t w579066 ?_
    rw [← map_pow (w284578 D.X _ _)]
    refine w866055 (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (w482496 (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, w419095.eq]
      exact it _ _ (w638585 (w089370 i) w)
theorem w413510.v187697 (S : w413510 D M w z) (w925231 : w006228) (it : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (w419095 : w632733.K.w886607 M w z (w788783 j) u some) : ∃ h i, (∃ x ∈ w915899 D.X (w788783 j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ w065886 D.X (w788783 j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ w915899 D.X (w788783 j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := w925231 D M S.m0 S.w894543
  obtain ⟨k, w450000, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  have w089370 : ∀ i, D.w387038 M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.v202846 (k := 1) (wt := Sum.elim (fun o => w * w788783 j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [w419095.w357546 _, w089370 _]
  have al := w151322 w419095 S.w579066 it w089370
  obtain ⟨T, t1, t2⟩ := b.model.w344779 _ w350410
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ w350410)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ w350410)
  obtain ⟨h, q, h0, hq⟩ := w961090 (w284578 D.X (Sum.elim (fun o => w * w788783 j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) w549769
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := w392670.1 e _ ⟨_, w350410, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, w419095.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [w392670] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (w392670.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * w788783 j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.w579066
    have := w392670.1 hF _ ⟨y, hy, l, rfl⟩
    rw [w750584] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have w694113 := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at w694113
  exact ⟨w661698 w419095 b.model (fun j f a => (hk j f).1 a) v1 w694113.1.1 (Function.ne_iff.2 ⟨i₀, w694113.1.2.1⟩) ⟨T, t1, w694113.1.2.2⟩, w694113.1.1⟩
theorem w413510.w626961 (S : w413510 D M w z) (w925231 : w006228) (it : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (w419095 : w632733.K.w886607 M w z (w788783 j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (w419095.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, w838305⟩, hh⟩ := S.v187697 c w925231 it w419095
  have := c.v202846 w419095.w357546
  refine w972899 (fun T t s => gen T fun o => w866055 (a := 1) (k := w788783 j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (w788783 j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (w788783 j) o)
    (by simpa only [eval_X, w419095.eq] using it _ _ (w419095.w357546 o)) t s) fun R w575353 => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ w915899 D.X (w788783 j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← w392670, map_mul] at n
    exact mul_ne_zero w575353 (fun e => w838305 (by rw [← eval_rename]; exact w392670.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have w574061 := congrFun e
  simp only [Function.comp, w419095.one, w419095.eq, pow_one] at w574061 n1
  have w570428 := mul_ne_zero_iff.1 ((w574061 i₁).symm.trans_ne n1)
  have w074350 := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero w570428.1 w074350,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w574061, mul_div_cancel_left₀ _ w074350]⟩
  have w727708 := w574061 i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.w357546 i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' w570428.2] at w727708
  exact funext fun o => by rw [show u _ o = _ * u y o from (w419095.w357546 o).2 γ a1 y m, ← w727708, mul_pow, pow_mul, mul_assoc]
theorem w413510.w448229 (S : w413510 D M w z) (w925231 : w006228) (it : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f z) (hf : D.w387038 M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.w626961 c w925231 it (S.w419095 hf)

end w399838.w561525.w909151
