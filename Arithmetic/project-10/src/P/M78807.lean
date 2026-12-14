module

public import P.M77331
public import P.M98024
public import P.M00188

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w398523
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

theorem v121621 (v : OnePoint K) : (w004295 v).det ≠ 0 := by
  rw [w554659]
  exact one_ne_zero

theorem w377899 {v w : OnePoint K} (h : v ≠ w) :
    w004295 v 0 0 * w004295 w 0 1 ≠ w004295 v 0 1 * w004295 w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [w004295]
  · simp [w004295]
  · simpa [w004295] using fun e => h (congrArg _ e.symm)

structure v409689 (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem w605105 (N : Finset (OnePoint K)) : v409689 N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem v409689.v017624 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : v409689 N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v w573381 => by simpa using (h.mem v).1 w573381) fun _ _ => rfl).symm

def w480057 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, w327685 (z v) (R v)) : v999155 M k where
  g v := w004295 (nd v)
  det _ := v121621 _
  w560302 _ _ h := w377899 (inj.ne h)
  z := z
  R := R
  int := int

def w850399 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) : ℝ :=
  ∑ v, 𝔟.v748064 (w004295 (nd v)) (z v) - 𝔟.v201174

theorem w334254 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, w327685 (z v) (R v)) (𝔟 : w657597 M) : (w480057 inj z R int).w850399 𝔟 = w850399 nd z 𝔟 := by
  simp only [w850399, 𝔟.w588048 (v121621 _) (int _)]
  rfl

def w390207 (θ : ℝ) (z : M.F) : M.F := (z.v933416 θ).v189190 1 0 one_pos

theorem w100375 (θ : ℝ) (z : M.F) (a : ℝ) : (w390207 θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [w390207]

theorem w475130 {z : M.F} {R : ℝ} (h : z.v804745 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    w327685 (w390207 θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [w100375, Int.ceil_intCast], ?_, ?_⟩ <;> rw [w100375]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem w900739 (𝔟 : w657597 M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.v748064 (w004295 v) (w390207 θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.v177768 (v121621 v) fun a => ?_
  rw [w100375, w100375]
  exact z.anti (sub_le_sub_left h _)

theorem w400881 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.v748064 (w004295 (nd v)) (w390207 θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => w900739 𝔟 (nd v) (z v)

theorem w485122 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    IntervalIntegrable (fun θ => w850399 nd (fun v => w390207 θ (z v)) 𝔟) volume 0 1 :=
  (w400881 nd z 𝔟).sub intervalIntegrable_const

theorem w739776 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    w850399 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, w850399 nd (fun v => w390207 θ (z v)) 𝔟 := by
  simp only [w850399]
  rw [intervalIntegral.integral_sub (w400881 nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => w900739 𝔟 (nd v) (z v)]
  simp only [𝔟.w527598 (v121621 _) (z _), w390207, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 w359321 : w657597 M}

theorem w747571 (inj : Function.Injective nd) (hz : ∀ v, (z v).v804745 R) (h : 𝔟.w015542) (h' : w359321.w015542) :
    w850399 nd z 𝔟 + w850399 nd z w359321 ≤ w850399 nd z (𝔟.v769418 w359321) + w850399 nd z (𝔟.v467638 w359321) := by
  simp only [w739776 nd z,
    ← intervalIntegral.integral_add (w485122 nd z _) (w485122 nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((w485122 nd z _).add (w485122 nd z _))
    ((w485122 nd z _).add (w485122 nd z _)) fun θ hθ => ?_
  simpa only [w334254] using
    (w480057 inj _ _ fun v => w475130 (hz v) hθ).w747571 h h'

theorem w222906 {M' : w322504.{0} K} (d : w322504.w976979 M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).v804745 R)
    (hz' : ∀ v, (d.w392085 (z v)).v804745 R) (h : 𝔟.w015542) :
    w850399 nd z 𝔟 ≤ w850399 nd (fun v => d.w392085 (z v)) (𝔟.w954380 d) := by
  rw [w739776, w739776 nd fun v => d.w392085 (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (w485122 nd z _)
    (w485122 nd _ _) fun θ hθ => ?_
  simpa only [w334254] using (w480057 inj _ _ fun v => w475130 (hz v) hθ).w222906 d
    (w480057 inj _ _ fun v => w475130 (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : w143928 K)

omit [Infinite K] in
theorem w639906 : Λ.Q 0 = 1 := by simp [w143928.Q]
omit [Infinite K] in
theorem w920938 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [w143928.Q, pow_succ']
omit [Infinite K] in
theorem w594712 (f : ℕ) : Function.Injective (Λ.v485831 f) := Function.LeftInverse.injective (Λ.w463702 f)

def w445346 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : w657597 M) : ℝ :=
  ∑ v ∈ N, 𝔟.w407179 Λ f v (z v) - 𝔟.v201174 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem v409689.w547063 (hN : v409689 N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : w657597 M) :
    w445346 Λ N z f 𝔟 = w850399 (Λ.v485831 f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [w445346, w850399, hN.v017624, sub_div, Finset.sum_div]
  rfl

theorem w034256 (hz : ∀ v, (z v).v804745 R) (f : ℕ) (h : 𝔟.w015542) (h' : w359321.w015542) :
    w445346 Λ N z f 𝔟 + w445346 Λ N z f w359321 ≤ w445346 Λ N z f (𝔟.v769418 w359321) + w445346 Λ N z f (𝔟.v467638 w359321) := by
  simp only [(w605105 N).w547063, ← add_div]
  exact div_le_div_of_nonneg_right (w747571 ((w594712 Λ f).comp (w605105 N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem w827632 {M' : w322504.{0} K} (d : w322504.w976979 M M') {y : M.F} (h : y.v804745 R) : (d.w392085 y).v804745 R where
  low a ha := (congrArg (d.w779923 Unit) (h.low a ha)).trans (d.w572680 Unit)
  high a ha := (congrArg (d.w779923 Unit) (h.high a ha)).trans (w560912.w309117 _ (d.w554937 Unit))

theorem w783498 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hz : ∀ v, (z v).v804745 R) (f : ℕ) (h : 𝔟.w015542) :
    w445346 Λ N z f 𝔟 ≤ w445346 Λ N (fun v => d.w392085 (z v)) f (𝔟.w954380 d) := by
  simp only [(w605105 N).w547063, w322504.w976979.w392085, ← w560912.w903514]
  exact div_le_div_of_nonneg_right (w222906 d ((w594712 Λ f).comp (w605105 N).inj)
    (fun _ => (hz _).smul _) (fun _ => w827632 d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end w398523
end w904492
end w357961
