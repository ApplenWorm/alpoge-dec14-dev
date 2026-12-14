import P.M14336
import P.M86607
import P.M90560
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X MvPowerSeries
open w476069.w413174 (w147120)
set_option maxHeartbeats 1000000 in
theorem w968267 (w303567 : w386815 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun e => w473265 e → w659710 e) (w599590 : w386815 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) w084715) (w398810 : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w322545) (w042884 : w030203) (w895915 : w557007) (w109001 : w772874) : w008462 := w581521.w380013.w672527.up (
  (w303567.v873474 (w599590.v873474 (w398810.v873474 (w386815.v873474 w042884 (w468030 w109001))))).mono fun {_ _ p _} e ⟨J, w599590, w398810, w042884, _, w109001⟩ r ok N 𝔞 P w548667 m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.w348426 r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.w187917 w548667 w m c ha o
  obtain rfl := w462661 e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.w668957 ha (r := r) pr.wn.1 F₀
  obtain ⟨w456038, w475049, G₁, ⟨φ₀, l₀, b⟩, q⟩ := w838122.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := w179757 w456038 constantCoeff
  have w586492 : k.map constantCoeff ∈ w476069.G e.H ⊤ ⊤ := w398810 _ a0.1 (by
    obtain ⟨k₁, -, -, w005041, c₃, z, t, -⟩ := w548667
    obtain ⟨E₁, o₁, e₁⟩ := w627938 J.v371353 t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, w894435, rfl⟩ := e.w369873.w857745 _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.w612557 (e.w.V.subtype.comp e.ι) (w147120 e.K.subtype v224196 (fun _ _ => trivial) w.1) ?_
    exact (v338785 _ _ _).symm.trans (v745273 o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (w147120 e.K.subtype v224196 (fun _ _ => trivial) w005041) w894435)
  have g1 : k ∈ w476069.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (w433939 (w179757 a0 C))]
    refine mul_mem (w599590 _ C _ (w939312 w456038 (w860305 (w179757 a0 C))) fun i j u => ?_) (w147120 (A' := ⊤) (C : e.W →+* w413510 1 e.W) (J.w731930 (.id _)) (fun _ _ => trivial) w586492)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← w769529 (w433939 a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (w433939 a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.w644784.2 p e.toLoc).2.2.2.2.2.1
  have w635820 : w394300 e a r.φ _ _ := ⟨φ₀, l₀, w529939 b r.ι r.w857491.2.1⟩
  obtain ⟨a', ha', κ, w753216, x', g, G₂, w530770, w412269, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.w758238 _ (c.pow_left 2) a ha _ _ _ (w318654 r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.v780494 ha o (J.v592540 r.w318654.1) w233179) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) w635820
    (w811678 (w858843 _) r.w318654.1 (w796729 q r.ι r.w857491.2.1) (J.w717462 ha r.w318654.1 r.w318654.2.1 w635820) (w433939 (w179757 w456038 _)) (w384863 w475049 _)
      (by rw [w508735]; exact w619113 n)) (w215020 pr.wn.2 _) (by rw [w508735]; exact w619113 n')
    (w556983 (w651492 (J.w241234 w599590 (J.w980970 w042884 w548667)).1 (w069746 (J.w731930 C) g1)) _) (w796729 (w040872 q pr.w067924) r.ι r.w857491.2.1)
  rw [← w684781, ← w883372 r.w857491.2.1, w857009 q] at s
  rw [← w678072 r.w857491.2.1] at q'
  obtain ⟨al, w741901⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (w318654 r) N a' ha' κ _ _ _ (w724033 r.w318654.1 s)
  have := w678882.v202846 r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (w262505 ((J.w113447 J.pS).w123412 pr).up (w275190 w456038)).2.1
  obtain ⟨f', k', F', t⟩ := w109001 r _ _ _ x' G₂ _ g (w990750.w219399 e ha' l₁) (w895915 p _ _ a'.t ⟨a'.w589363, a'.w619158⟩ a'.w368920) w530770 (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.w318654.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (w684781 r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (w741901 i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) w412269
    (w215020 pr.wn.2 _) b' q'
  have w265582 : w967104 a a' r N κ f f' (k'⁻¹ * w684781 r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, w102200 t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.w293067 r N 𝔞
  obtain ⟨z, Y, w646542, -, -, tr⟩ := R.w756910 _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ w265582 F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, w573381⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev w573381
  obtain ⟨y', E'', w696705⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev w573381).2.1 _).symm.trans (congrArg ev ((congrArg i (J.w291354 ha' h).symm).trans (J.w220534 ha' R.pd w646542 h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.w459576 w753216 m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', w696705, rfl⟩, by
    rwa [mul_assoc, K.w282462 J.v371353 m.1, mul_one]⟩)
end w581521.w380013.w559729
