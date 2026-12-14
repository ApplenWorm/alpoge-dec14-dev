import P.M39760
import P.M55676

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w307310
open Matrix w260135 Filter Topology IntermediateField
open w810138 (v460876 w300491 w613553 w040329 v886128)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def w779333 (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => w276667 l (u (d * l ^ k))) atTop (𝓝 V)
theorem w779333.v122109 {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : w779333 u V) :
    Tendsto (fun k => w276667 l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem w687630 {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ w635444 l ∧ V⁻¹.1 ∈ w635444 l) ∧ w779333 u V.1 ∧ w779333 u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := w554129 l h
  obtain ⟨V', m', a'⟩ := w554129 l h'
  have e1 : V' * V = 1 := v999886 (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (w779333.v122109 a').mul (w779333.v122109 a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem w196770 {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => w276667 l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => w276667 l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => w276667 l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => w737769 fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem w229132 {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => w276667 l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (w737769 fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem v343061 (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * w342685 _ a = w342685 _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := w857388 (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← w565251, k, w222755]⟩

variable {D : w063846} {g : ℕ} {U U' : w508236 D.n} {u : ℕ → w427199 D.n ℤ} {v : ℕ → v460876 g ℤ} {w : w427199 D.n ℚ_[l]} {V : v460876 g ℚ_[l]}
theorem w265582 (h : w779333 v V) {a b : v460876 g ℚ} (k : w810138.w502244 v v a b) : V * w342685 _ a = w342685 _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * w276667 l A = w276667 l B * V := v999886 (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.v122109.mul_const _) (by simp only [map_mul]; exact h.v122109.const_mul _) fun k => c _ (pp k)
  rw [← w269026, ← w269026, show w622489 A = _ from e1, show w622489 B = _ from e2, w556455, w556455, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem w481399 {σ : ℂ ≃+* ℂ} {τ τ' : w300491 g} (m : w810138.w180751 σ τ τ' v) (h : w779333 v V) (X : v460876 g ℚ_[l]) :
    v201174 V * V * X = X * (v201174 V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have w796129 : w276667 l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => w276667 l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, w796129]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.v122109).mul_const _).mul h.v122109
  have t2 := (w196770 t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * w276667 l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, w796129, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show v201174 V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [v201174, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem w133764 (h : w779333 u w) (c : v743419 u U U') : ∀ x ∈ w650785 U ℚ_[l], w *ᵥ x ∈ w650785 U' ℚ_[l] := by
  refine w275352 (P := (w650785 U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b w747348 w583709 using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (w650785 U' ℚ_[l])).mem_of_tendsto (w229132 (h 1 one_pos) w583709)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, w747348 k, funext fun i => Rat.cast_intCast _⟩)
theorem w368647 {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {A : v460876 g ℤ} {d : ℕ} {a : w295602 D.n ℤ} (h : v886128 A = (d : ℚ) • ρ (w684624 a)) :
    w276667 l A = (d : ℚ_[l]) • w541791 ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← w269026, show w622489 A = _ from h, w556455, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (w684624 a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, w356792]
  rfl
theorem w944199 (hw : w779333 u w) (hV : w779333 v V) {ρ ρ' : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} (c : v743419 u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : v460876 g ℤ), w684624 a ∈ U → w684624 b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      v886128 A = (d : ℚ) • ρ (w684624 a) → v886128 B = (d : ℚ) • ρ' (w684624 b) → w810138.w217070 N (v N * A) (B * v N)) :
    ∀ x ∈ w650785 U ℚ_[l], V * w541791 ρ _ x = w541791 ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := w697850 ρ
  obtain ⟨e', q', R'⟩ := w697850 ρ'
  refine w275352 (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ w541791 ρ _) (LinearMap.mulRight _ V ∘ₗ w541791 ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * w541791 ρ _ _ = w541791 ρ' _ (w *ᵥ _) * V
  choose b w747348 w583709 using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have w462446 : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (w583709 k i).mul_left _
  have t := ((((w541791 ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (w229132 (hw d p) w462446)).const_smul (d : ℚ_[l])).mul hV.v122109
  have := v999886 (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.v122109.mul_const _) (t.congr fun k => by rw [map_mul, w368647 (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [w896538]; exact U.smul_mem _ m) (by rw [w896538]; exact U'.smul_mem _ (w747348 k)) (w462446 k) hA (hB k)
  rw [w368647 hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem w391106 (a1 : w810138.w496287) (a3 : w810138.w035968) (w748634 : w234091.w276988) (w510753 : w183055) (w482155 : w234091.w706953) (w744206 : w590087) (S : w911996) : w563263 S := fun D g => by
  obtain ⟨ζ, w174531, mk⟩ := w575726 a1 g
  obtain ⟨_, w744206⟩ := w744206 D g
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (w748634 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, w915672⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, w032096, d, p, H⟩ := w510753 S D g U ρ σ y y u τ τ' v un.re mu mv w915672
  obtain ⟨u', mu', w542239⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', w998745, w136914⟩, en⟩ := a3 g σ τ τ' v mv
  choose V w844658 w486047 _ using fun (l : ℕ) (_ : Fact l.Prime) => w687630 l mv.w555095 w998745.w555095 w136914
  choose w w247127 w187560 w850106 using fun (l : ℕ) (_ : Fact l.Prime) =>
    w687630 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 w542239
  have c1 := w482155 _ _ _ _ _ _ mu un.re.1
  have c2 := w482155 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => w878896 (K := ℚ_[2]) (by
    have := w133764 (w187560 2 f) w032096 _ (w133764 (w850106 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := v343061 (V 2 f)
  have k : ∀ b ∈ w413114 U ρ i, (∀ l h, (V l h).1 * w342685 _ b = w342685 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      w342685 ℝ (γ.1 * b * γ⁻¹.1) * w040329 τ' = w040329 τ' * w342685 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', w456038, w475049⟩ := en b ((w744206 y U ρ τ i un).w010438 b m).1.symm
    rw [hγ b b' (w265582 (w486047 2 f) w456038)]
    exact ⟨fun l h => w265582 (w486047 l h) w456038, w475049.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨w844658 l h, w247127 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨w133764 (w187560 l h) c1 x m, w133764 (w850106 l h) c2 x m⟩, w944199 (w187560 l h) (w486047 l h) w032096 p H x m⟩⟩, v, mv⟩
  have e : v201174 (V 2 f)⁻¹.1 * v201174 (V 2 f).1 = 1 := by rw [← w288762, Units.mul_inv, w647321]
  rw [w762776, w762776, ← one_mul ((V 2 f).1 * _), ← one_mul (v201174 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (v201174 (V 2 f).1),
    w481399 mv (w486047 2 f), ← mul_assoc (v201174 (V 2 f).1), w145215 ((k b m).1 2 f) rfl rfl, mul_assoc]

end w581521.w418758.w307310
