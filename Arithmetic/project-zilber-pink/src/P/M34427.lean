import P.M55092
import P.M45664

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
section
variable {n m : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime]
theorem w173725 {R : Type} [CommRing R] {g : w427199 n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem w616516 {g : w427199 n ℚ_[l]} {a b} (h : w435135 L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, w173725 e])
theorem w672745 (κ : ℚ_[l] →+* ℂ) (a : w295602 n ℚ) : κ ∘ w827376 a = w512442 n a := funext fun _ => map_ratCast κ _
theorem w942966 (κ : ℚ_[l] →+* ℂ) {a b : w295602 n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← w600122, ← w608183.w123324.v337269]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem w002853 {t : w295602 n ℚ} {b} (h : ad L ℂ (w512442 n t) *ᵥ b = 0) : b ∈ v015092 (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  w101330.2 fun φ => funext fun i => by
    simpa [w953561, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem w874868 {V W : w508236 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ v015092 V, ∀ b ∈ v015092 W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (w121806 (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (w190160 (W' := ⊥) h a u b v)
end
theorem w070838 {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (w277002 : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact w407332 x p q
theorem w093156 {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (w693794 x c)
theorem v527400 {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : w063846} {S : w911996}
theorem v675756 (w174216 : w387882) (w481204 : w775030) {y U t B} (g : w997872 D y U t B) (m : w202300 D (v657442 D U)) {A a b : w295602 D.n ℂ} (r : w682062 D (v657442 D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (w512442 _ (w684624 t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (w512442 _ (w684624 t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := w481204 D U y g.w336717.1.1
  obtain ⟨w617143, w020316⟩ := w174216 D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (w020316 a (w617143 a p))
  rw [mulVec_add, w605519, w874868 (fun a u b v => w860166.1 v a u) s hs.1 _ (w451526 (s2.ge g.w524655.1.1)), neg_zero, zero_add] at p'
  rw [w512220, add_mulVec, w617143 b q s hs, zero_add]
  exact w874868 g.w524655.2.2 c (w227722.ge ⟨s2 ▸ hc, w002853 p'⟩) b (w002853 q')
theorem w694301 {U : w508236 D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', w684624 b' = q • w684624 b ∧ w684624 b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • w684624 a - w684624 b) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) : D.v699124 U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem w783540 (gen : w802107) (w174216 : w387882) (w510753 : w761101) (log : w938007) (w378702 : w621504) (w481204 : w775030) (w322294 : w608183.w210422) : w105489 S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, w641148⟩ := x.w265582.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, w265582⟩ := x.w265582.2.2.1 x.ar.1 D (w909258 s) ⟨by_contra fun e => d.cut.w996675.1.1 (funext fun i => absurd i.pos e),
    d.cut.w996675.1.2⟩ r₀ r2
  obtain ⟨b, w902116⟩ := gen D
  obtain ⟨w⟩ := (w322294 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.w336717.1).1
  obtain ⟨g1, ⟨N, n1, w570428⟩, -⟩ := w902116 y U t B g m
  have n0 := w570428.1
  obtain ⟨r, k₁, _, w575353, w797567, w331580, w614456, h⟩ := w265582 y k η _ t ((B + 1) * N) (w641148 y i.1 hy) i o g1 (w694301 (by positivity) (B + 1) (by simp) fun a =>
    (w570428.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [w684624], h⟩) fun j => (g.w524655.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have w512593 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w838305 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    w541109 (le_of_eq_of_le (by push_cast; ring) (w407332 (w838305 p q) (v527400 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (w380233 (w838305 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (w541109 (v527400 (a := B + 2) (by simp only [X]; linarith)) b))
        (v527400 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := w838305 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, w070838 x0 w575353 (by omega) (w797567.trans h0) (w093156 x0 _), inferInstance,
    w331580.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (w378702 k₁).2 q O σ p fun e => n ((w614456 q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn w706241 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (w488808 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ w183225.1 σ.2 a (l j)) (e ▸ hγ)
    ((w494461 (by omega) hγ).1 cn) (w510753 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (w942966 w.κ).1 (v675756 w174216 w481204 g m ((w706241.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.w336717.1)
        ((w942966 _).2 (w616516 hA p)) ((w942966 _).2 (w616516 hA q)) (w672745 w.κ (w684624 t) ▸ (w942966 _).2 p') (w672745 w.κ (w684624 t) ▸ (w942966 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨w090264 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (w838305 p p.cast_nonneg)) (by omega))⟩
end w581521.w248003.w529457
