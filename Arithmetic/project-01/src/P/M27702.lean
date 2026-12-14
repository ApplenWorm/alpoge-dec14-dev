import P.M47487

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace w675311.w776185.w792351
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (w819849 : V)
def w142759 : Prop := ∀ W : Submodule ℂ V, w819849 ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def w444452 (D : V →L[ℂ] V) (φ : F → F) : Prop := D w819849 = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def w792328 (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K w819849 = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e w819849} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem w145165 (c : w142759 e w819849) {Z : V →L[ℂ] V} (h0 : Z w819849 = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem v284890 (c : w142759 e w819849) (a : w444452 e w819849 D φ) (b : w444452 e w819849 D' φ') {ψ : F → F} (w586492 : Γ w819849 = w819849) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| w145165 c (by simp [a.1, b.1, w586492]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem w444452.ext (c : w142759 e w819849) (a : w444452 e w819849 D φ) (b : w444452 e w819849 D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using v284890 (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem w444452.congr (a : w444452 e w819849 D φ) (h : ∀ ξ, φ ξ = φ' ξ) : w444452 e w819849 D φ' := funext h ▸ a
theorem w444452.add (a : w444452 e w819849 D φ) (b : w444452 e w819849 D' φ') : w444452 e w819849 (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem w444452.smul (a : w444452 e w819849 D φ) (c : ℂ) : w444452 e w819849 (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem w444452.v480196 (a : w444452 e w819849 D φ) : w444452 e w819849 (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem w444452.v056009 (a : w444452 e w819849 D φ) (b : w444452 e w819849 D' φ') : w444452 e w819849 (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem w444452.v078602 [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, w444452 e w819849 (D j) (φ j)) : w444452 e w819849 (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem w792328.mul (w221971 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : w792328 e w819849 K l) (ζ : F) : w444452 e w819849 (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - w221971 ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem w792328.ext (c : w142759 e w819849) (a : w792328 e w819849 K l) (b : w792328 e w819849 K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| w145165 c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem w792328.v248192 (a : w792328 e w819849 K l) (b : w792328 e w819849 K' l') (s t : ℂ) : w792328 e w819849 (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem w792328.v078602 [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, w792328 e w819849 (K j) (l j)) (w : ι → ℂ) :
    w792328 e w819849 (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem w792328.wt (c : w142759 e w819849) (b : w792328 e w819849 K l) (a : w444452 e w819849 D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| w145165 c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem v156606 {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem v407508 {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem v663616 (h0 : D w819849 = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod w819849) = (L.length : ℂ) • L.prod w819849 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod w819849)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem w265582 (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K w819849 = 0 ∨ K ∈ L) : K (L.prod w819849) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact v407508 (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem w300442 (c : w142759 e w819849) (a : w444452 e w819849 D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • w819849 := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ w819849) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem v532100 {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • w819849) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod w819849 := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, w570428⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih w570428 (a' j u) (fun k m => v407508 (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact v407508 (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => v407508 (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def w691908 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem w691908.mul (a : w691908 q X Y) (b : w691908 q X' Y') : w691908 q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem w691908.v121055 (a : w691908 q X Y) (b : w691908 q X' Y') : w691908 q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem w691908.v078602 [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, w691908 q (X j) (Y j)) : w691908 q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem w691908.w755921 (a : w691908 q X X) (b : w691908 q Y Y) : w691908 q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    w691908 q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def w727035 (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem w125522 (s : ℂ) : w727035 ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem v383305 : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem w942729 (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem w024272 : w727035 ξ (-I) (I • w) = I * w727035 ξ (-I) w ∧ w727035 ξ I (I • w) = -I * w727035 ξ I w := by
  simp only [w125522, v383305, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem v989340 : ∑ j, w727035 ξ (-I) (Pi.single j 1) * w j = w727035 ξ (-I) w ∧ ∑ j, w727035 ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = w727035 ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [w942729, (w024272 _ _).1]
    linear_combination -(re_add_im (w j)) * w727035 ξ (-I) (Pi.single j 1)
  · rw [w942729, (w024272 _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem w195091 (j : Fin n) : w833574 j w = w j := rfl
theorem w170962 : w391106 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem w217168 (X : E n →L[ℝ] E n) : v034485 X (I • w) = -(I • v034485 X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [v383305, map_neg, smul_comm I, smul_add I, v383305, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem w165243 (j : Fin n) : w727035 (w833574 j) (-I) w = w j ∧ w727035 (w833574 j) I w = 0 ∧ w727035 (w391106 (w833574 j)) (-I) w = 0 ∧ w727035 (w391106 (w833574 j)) I w = starRingEnd ℂ (w j) := by
  simp only [w125522, w170962, w195091, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : w451715 n V) (X : E n →L[ℝ] E n)
theorem w238967 : G.w136914 w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [w451715.w136914, neg_smul, sub_eq_add_neg]
theorem w492569 : w792328 G.e G.w819849 (G.i w) fun ξ => ξ w := ⟨G.w657634 w, fun ξ => G.w070244 ξ w⟩
theorem w392221 : w792328 G.e G.w819849 (G.w136914 w) fun ξ => w727035 ξ (-I) w := w238967 w G ▸ (w492569 w G).v248192 (w492569 _ G) _ _
theorem w882545 : w792328 G.e G.w819849 (G.w037855 w) fun ξ => w727035 ξ I w := (w492569 w G).v248192 (w492569 _ G) _ _
theorem w015032 : w444452 G.e G.w819849 (∑ j, G.e (w833574 j ∘L X) * G.a' j) fun ξ => w727035 ξ (-I) ∘L X :=
  (w444452.v078602 fun j => (w392221 _ G).mul G.w221971 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (v989340 ξ (X y)).1
theorem w271599 : w444452 G.e G.w819849 (∑ j, G.e (w391106 (w833574 j) ∘L X) * G.b' j) fun ξ => w727035 ξ I ∘L X :=
  (w444452.v078602 fun j => (w882545 _ G).mul G.w221971 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (v989340 ξ (X y)).2
theorem w396367 : w444452 G.e G.w819849 (G.w107538 X) fun ξ => ξ ∘L X := by
  rw [w451715.w107538, Finset.sum_add_distrib]
  refine ((w015032 G X).add (w271599 G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show w727035 ξ (-I) (X y) + w727035 ξ I (X y) = ξ (X y)
  simp only [w125522]
  ring
theorem w225860 : w444452 G.e G.w819849 G.N fun ξ => -I • ξ ∘L w473444 n := by
  rw [w451715.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((w015032 G (.id ℝ _)).add (w271599 G (.id ℝ _)).v480196).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show w727035 ξ (-I) y + -w727035 ξ I y = -I * ξ (I • y)
  simp only [w125522]
  ring
theorem w069785 : w727035 (-I • ξ ∘L w473444 n) (-I) w = w727035 ξ (-I) w ∧ w727035 (-I • ξ ∘L w473444 n) I w = -w727035 ξ I w := by
  have : ∀ y, (-I • ξ ∘L w473444 n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [w125522, this, v383305, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem v099017 : G.h = G.w107538 (.id ℝ _) - (n : ℂ) • 1 := by
  rw [w451715.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem w027302 (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((w225860 G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem w219439 (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((w225860 G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem w141433 (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((w392221 _ G).2 _).trans (by simp [(w165243 _ j).1])
theorem w128421 (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((w882545 _ G).2 _).trans (by simp [(w165243 _ j).2.2.2])
theorem w827376 : w691908 G.q (G.w136914 w) (G.w037855 w) ∧ w691908 G.q (G.w037855 w) (G.w136914 w) := w691908.w755921 (G.w168633 _) (G.w168633 _)
end w675311.w776185.w792351

namespace w675311.w776185
open w792351
theorem w461615 : w175199 → w306521 → w451153 := by
  intro w446746 _ n V _ _ _ G
  have c : w142759 G.e G.w819849 := G.cyc
  have d1 := w396367 G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (w833574 j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((w392221 w G).2 ξ).trans (by simp only [w125522, neg_mul, ← sub_eq_add_neg]), (w882545 w G).2 ξ, (w827376 w G).1,
      (w392221 w G).ext c (w792328.v078602 (fun j => w392221 _ G) w) fun ξ => (v989340 ξ w).1.symm⟩, fun X => (w396367 G X).2, fun X => (w396367 G X).1,
    fun A X X' h => ⟨v284890 c (w396367 G X) (w396367 G X') (G.w586915 A) (G.w076431 A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (w225860 G).ext c ((w396367 G _).smul _) fun _ => rfl, v099017 G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨w265582 _ (mem fun k => G.w221971 _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), w265582 _ (mem fun k => ((w882545 _ G).2 _).trans (by simp [(w165243 _ k).2.1])) (.inl (w882545 _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((w225860 G).v056009 (w015032 G _)).ext c ((w015032 G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((w396367 G _).smul _).ext c (((w015032 G _).add (w271599 G _).v480196).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, v034485 X (A y) = A (v034485 X' y) := DFunLike.congr_fun
      ((((w446746 n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg v034485 h).trans (((w446746 n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (w727035 ξ s ∘L v034485 X) ∘L A = w727035 (ξ ∘L A) s ∘L v034485 X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, w125522, a, l (v034485 X' y)]
    exact ⟨v284890 c (w015032 G _) (w015032 G _) (G.w586915 A) (G.w076431 A) fun ξ => b ξ _,
      v284890 c (w271599 G _).v480196 (w271599 G _).v480196 (G.w586915 A) (G.w076431 A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [v099017]
    exact ⟨(w027302 G j).trans (one_smul _ _).symm, w219439 G j, (w392221 _ G).wt c (w225860 G) _ fun ξ => by simp [(w069785 ξ _).1, -neg_smul],
      (w882545 _ G).wt c (w225860 G) _ fun ξ => by simp [(w069785 ξ _).2, -neg_smul], v156606 ((d1.2 _).trans (one_smul _ _).symm) _, v156606 ((d1.2 _).trans (one_smul _ _).symm) _,
      v156606 ((w392221 _ G).wt c d1 _ fun ξ => by simp) _, v156606 ((w882545 _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine w691908.v078602 fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (w391106 (w391106 (w833574 j))) := by
      rw [show w391106 (w391106 (w833574 j)) = w833574 j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (w141433 G j), eq_sub_of_add_eq (w128421 G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (w691908.mul (G.w745872 (w833574 j)) (w827376 (Pi.single j 1) G).1).v121055 (w691908.mul (G.w745872 (w391106 (w833574 j))) (w827376 (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (v663616 (w225860 G).1 _ (mem (w027302 G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [v099017]
    exact sub_eq_zero.2 ((v663616 d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [w451715.top, List.ofFn_eq_map]
    refine v532100 (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => w300442 c d1 (by simp [w451715.w107538, x, y])) (w141433 G)
      (fun j k m => (add_comm _ _).trans (((w392221 _ G).2 _).trans (by simp [(w165243 _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [w451715.a', w238967]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * w727035 ξ (-I) (v034485 X (I • y)) - w727035 (-I • ξ ∘L w473444 n) (-I) (v034485 X y) = -2 * w727035 ξ (-I) (v034485 X y)
    rw [w217168, map_neg, (w024272 _ _).1, (w069785 _ _).1]
    linear_combination w727035 ξ (-I) (v034485 X y) * I_mul_I
  · rw [w451715.w128196, ← Finset.sum_neg_distrib]
    refine w691908.v078602 fun j => ?_
    have e : G.b' j * G.e (w391106 (w833574 j) ∘L v034485 X) = -(G.e (w391106 (w833574 j) ∘L v034485 X) * G.b' j) := eq_neg_of_add_eq_zero_right (((w882545 _ G).2 _).trans (by
      have := (w165243 (v034485 X (Pi.single j 1)) j).2.2.1
      simp only [w125522, ContinuousLinearMap.comp_apply, w217168, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ w691908.mul (G.w745872 (w833574 j ∘L v034485 X)) (w827376 (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (w727035 ξ (-I) (v034485 X y) + -w727035 ξ I (v034485 X y))
    have : I • v034485 X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, v383305, sub_eq_add_neg]
    simp only [w125522, this, map_smul, real_smul]
    push_cast
    ring
end w675311.w776185
