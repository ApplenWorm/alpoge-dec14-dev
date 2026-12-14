import P.M05259
import P.M28784

noncomputable section

namespace w439130.w705092.Cone
open v746865

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem w843150 {U : w166840 X n} {B : X → ℝ} (h : U.w026923 B) : U.w021741 B :=
  Submodule.subset_span h

private theorem w553471 {U : w166840 X n} {φ : X → ℝ} (c : ℝ) (hα : U.w026923 U.α)
    (h : U.w026923 (φ + c • U.α)) : U.w021741 φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (w843150 h) (Submodule.smul_mem _ c (w843150 hα))

private theorem w696551 (hP : w525041) (U : w166840 X n) {T : v930162 X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.v137734 φ) (h' : T.v137734 φ') : T.v137734 (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem v844402 (hP : w525041) (U : w166840 X n) (T : v930162 X n) : T.v137734 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem v789598 (A : w712604 k K n) (P : v056680 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : w166840 (w703009 R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • v847804 A U c (w569275 A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.v456095 0 + ((j : ℤ) : ℝ) • P.v456095 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.v456095 4 + ((r : ℤ) : ℝ) • P.w641148 := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem w256572 (A : w712604 k K n) (P : v056680 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : w166840 (w703009 R) n) (c M j e r : ℕ) :
    v847804 A U c (w569275 A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem w064042 : w203532 := by
  intro h principal exact finite base w150829 k K _ _ _ _ n c P A a l R U w604799 w066773 hvol hlead w318535 hunit w688553
    hm B hn w836948 w557112 w315002
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨w559697, w619423, N, b, T, w568087, ψ, σ, a₀, w651147, w737373, hle, hle', hθ, w697535, w809230, hT⟩ :=
    w150829 k K (n + 1) c P A a l R U w604799 w066773 hvol hlead w318535 hunit w688553 hm
  set κ := v847804 A U c (w569275 A a)
  have w329077 : U.w712291 := w688553.w023062
  have w660042 : U.w169128 := w329077.1
  obtain ⟨-, -, -, -, -, -, hα, -, w123776⟩ := h.w727006.w998366 (n + 1) (w703009 R) U w660042
  have hcovers : v665085 U T := w737373.covers
  have w420502 : U.w021741 κ := w553471 _ hα w809230
  have w735314 : U.w021741 ((P.m : ℝ) • ψ) := w553471 _ hα w697535
  have w425725 : U.w021741 ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ w735314
  have w258124 : U.w021741 P.θ :=
    Submodule.sub_mem _ (w843150 (w559697 2)) (w843150 (w559697 3))
  have w192696 : ∀ v, U.w021741 (U.w392675 ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (w843150 hα))
      (Submodule.smul_mem _ _ w735314)) (Submodule.smul_mem _ _ w420502)
  have w407245 : ∀ M j e r, U.w021741 (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ w420502)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (w843150 (w559697 0)) (w843150 (w559697 1)))))
      (Submodule.smul_mem _ _ (w843150 (w559697 4)))) (Submodule.smul_mem _ _ (w843150 w619423))
  have w012237 : ∀ v γ, (T γ).v137734 (U.w392675 ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have w257099 : U.w392675 ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [w166840.w392675]
    rw [w257099]
    exact w696551 principal U _ (w696551 principal U _
      (w696551 principal U _ (v844402 principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have w698507 : ∀ M j e r γ, (T γ).v137734 (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [v789598]
    refine w696551 principal U _ (w696551 principal U _ (w696551 principal U _
      (w696551 principal U _ (w696551 principal U _ (v844402 principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have w216390 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).v137734 Λ) → B.w723051 U κ Λ := fun Λ hΛ w609081 =>
    h.w045661 (n + 1) N (w703009 R) U B T P.θ κ Λ (fun γ => a (b γ)) w329077 hcovers (w123776 κ w420502).1 hΛ
      (fun γ => ⟨(hT γ).1, w609081 γ, (hT γ).2.1⟩) w557112
  have w270241 : B.w736986 U ψ κ P.θ P.m :=
    { w023062 := w329077
      pos := hm
      bound := h.bound (n + 1) (w703009 R) U B ψ w660042 w425725
        (((principal (n + 1) (w703009 R) U P.ψ ψ).2.2.2 hle').2.2 hle B w836948)
      w998487 := h.w998487 (n + 1) (w703009 R) U B P.θ w660042 w258124 w557112 w315002
      w825250 := h.w825250 (n + 1) N (w703009 R) U B T P.θ (fun γ => a (b γ)) w329077 hcovers (fun γ => (hT γ).1) w557112
      free := ⟨c, w809230, w697535⟩
      boundary := ⟨⟨P.v456095 2, P.v456095 3, w559697 2, w559697 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (w703009 R) U T P.θ κ (fun γ => a (b γ)) w329077 hcovers (w123776 _ w258124).1
        (w123776 κ w420502).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      w045661 := fun v => w216390 _ (w123776 _ (w192696 v)).1 (w012237 v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (w703009 R) U _ w568087 T σ a₀ w329077 w651147 w737373 _ (w192696 v)
        (w012237 v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(w123776 _ (w407245 M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (w703009 R) B U ψ κ P.θ w270241 ε hε
    obtain ⟨C, hC⟩ := hle'
    have w630672 : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (w703009 R) U _ _).2.2.2 w630672).2.1 hpos
  · rw [← w256572]
    exact base (n + 1) (w703009 R) U B κ _ w660042
      (w216390 _ (w123776 _ (w407245 M j e r)).1 (w698507 M j e r))

end w439130.w705092.Cone
