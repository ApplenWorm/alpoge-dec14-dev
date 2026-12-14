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
  induction v using OnePoint.rec <;> simp [w004295, Matrix.det_fin_two]

theorem w377899 {v w : OnePoint K} (h : v ≠ w) :
    w004295 v 0 0 * w004295 w 0 1 ≠ w004295 v 0 1 * w004295 w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [w004295, eq_comm]

structure v409689 (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem w605105 (N : Finset (OnePoint K)) : v409689 N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun w573381 => ⟨N.equivFin ⟨v, w573381⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem v409689.v017624 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : v409689 N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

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
    (int : ∀ v, w327685 (z v) (R v)) (𝔟 : w657597 M) : (w480057 inj z R int).w850399 𝔟 = w850399 nd z 𝔟 :=
  congrArg (· - 𝔟.v201174) <| Finset.sum_congr rfl fun v _ =>
    (w657597.w588048 (v121621 (nd v)) 𝔟 (int v)).symm

def w390207 (θ : ℝ) (z : M.F) : M.F := (z.v933416 θ).v189190 1 0 one_pos

theorem w100375 (θ : ℝ) (z : M.F) (a : ℝ) : (w390207 θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [w390207]

theorem w475130 {z : M.F} {R : ℝ} (h : z.v804745 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    w327685 (w390207 θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [w100375, w100375, Int.ceil_intCast], ?_, ?_⟩ <;> rw [w100375]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem w467599 (𝔟 : w657597 M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.v748064 (w004295 v) (w390207 θ z) := fun θ θ' hθ =>
  w657597.v177768 (v121621 v) 𝔟 fun a => by
    simpa only [w100375] using z.anti (by linarith)

private theorem w243138 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    Monotone fun θ => ∑ v, 𝔟.v748064 (w004295 (nd v)) (w390207 θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => w467599 𝔟 (nd v) (z v) hθ

theorem w900739 (𝔟 : w657597 M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.v748064 (w004295 v) (w390207 θ z)) volume 0 1 :=
  (w467599 𝔟 v z).intervalIntegrable

theorem w400881 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.v748064 (w004295 (nd v)) (w390207 θ (z v))) volume 0 1 :=
  (w243138 nd z 𝔟).intervalIntegrable

theorem w485122 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    IntervalIntegrable (fun θ => w850399 nd (fun v => w390207 θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (w243138 nd z 𝔟 hθ) _

theorem w739776 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : w657597 M) :
    w850399 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, w850399 nd (fun v => w390207 θ (z v)) 𝔟 := by
  simp [w850399, intervalIntegral.integral_sub (w400881 nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => w900739 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => w657597.w527598 (v121621 _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 w359321 : w657597 M}

theorem w747571 (inj : Function.Injective nd) (hz : ∀ v, (z v).v804745 R) (h : 𝔟.w015542) (h' : w359321.w015542) :
    w850399 nd z 𝔟 + w850399 nd z w359321 ≤ w850399 nd z (𝔟.v769418 w359321) + w850399 nd z (𝔟.v467638 w359321) := by
  have I := w485122 nd z
  simp only [w739776 nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [w334254] using (w480057 inj _ _ fun v => w475130 (hz v) hθ).w747571 h h'

theorem w222906 {M' : w322504.{0} K} (d : w322504.w976979 M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).v804745 R)
    (hz' : ∀ v, (d.w392085 (z v)).v804745 R) (h : 𝔟.w015542) :
    w850399 nd z 𝔟 ≤ w850399 nd (fun v => d.w392085 (z v)) (𝔟.w954380 d) := by
  rw [w739776, w739776]
  refine intervalIntegral.integral_mono_on zero_le_one (w485122 _ _ _)
    (w485122 _ _ _) fun θ hθ => ?_
  simpa only [w334254] using (w480057 inj _ _ fun v => w475130 (hz v) hθ).w222906 d
    (w480057 inj _ _ fun v => w475130 (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : w143928 K)

omit [Infinite K] in
theorem w639906 : Λ.Q 0 = 1 := by simp [w143928.Q]
omit [Infinite K] in
theorem w920938 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [w143928.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem w594712 (f : ℕ) : Function.Injective (Λ.v485831 f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def w445346 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : w657597 M) : ℝ :=
  ∑ v ∈ N, 𝔟.w407179 Λ f v (z v) - 𝔟.v201174 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem v409689.w547063 (hN : v409689 N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : w657597 M) :
    w445346 Λ N z f 𝔟 = w850399 (Λ.v485831 f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [w445346, w850399, w657597.w407179, sub_div, Finset.sum_div, hN.v017624]
  rfl

theorem w034256 (hz : ∀ v, (z v).v804745 R) (f : ℕ) (h : 𝔟.w015542) (h' : w359321.w015542) :
    w445346 Λ N z f 𝔟 + w445346 Λ N z f w359321 ≤ w445346 Λ N z f (𝔟.v769418 w359321) + w445346 Λ N z f (𝔟.v467638 w359321) := by
  have hE := w605105 N
  simp only [hE.w547063 Λ z f, ← add_div]
  gcongr ?_ / _
  exact w747571 ((w594712 Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem w827632 {M' : w322504.{0} K} (d : w322504.w976979 M M') {y : M.F} (h : y.v804745 R) : (d.w392085 y).v804745 R :=
  ⟨fun a ha => (congrArg (d.w779923 Unit) (h.low a ha)).trans (d.w572680 Unit),
    fun a ha => (congrArg (d.w779923 Unit) (h.high a ha)).trans d.w119263⟩

theorem w783498 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hz : ∀ v, (z v).v804745 R) (f : ℕ) (h : 𝔟.w015542) :
    w445346 Λ N z f 𝔟 ≤ w445346 Λ N (fun v => d.w392085 (z v)) f (𝔟.w954380 d) := by
  have hE := w605105 N
  rw [hE.w547063 Λ z f, hE.w547063 Λ _ f]
  gcongr
  simpa only [w322504.w976979.w547964] using w222906 d ((w594712 Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => w827632 d ((hz _).smul (Λ.Q f))) h

end w398523
end w904492
end w357961
