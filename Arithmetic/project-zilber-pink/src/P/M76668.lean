import Mathlib
import P.M20025

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open MvPolynomial Classical
open w209888 (w212964 w816164)

section w965856
variable {D : w063846}

theorem w436582 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem w914490 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem w558685 (c : ℂ) : D.w750543 (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem w664157 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (h : Set.EqOn f g D.X) : D.w750543 g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem w717309 {f g : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) (h : Set.EqOn f g D.X) : g ∈ D.w414667 := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨w664157 h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem w668077 (c : ℂ) : (fun _ => c : w295602 D.n ℝ → ℂ) ∈ D.w414667 :=
  ⟨w558685 c, ‖c‖, 0, fun y _ => by simp⟩

theorem w040003 {f g : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) (hg : g ∈ D.w414667) : f + g ∈ D.w414667 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨w436582 h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have w087246 : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have w105579 : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 w087246 (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 w105579 (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem w171835 {f g : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) (hg : g ∈ D.w414667) : f * g ∈ D.w414667 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨w914490 h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have w087246 : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have w105579 : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) w087246) (mul_le_mul_of_nonneg_right (le_abs_self C') w105579)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem w428152 {ι : Type} (s : Finset ι) (g : ι → w295602 D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.w414667) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.w414667 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact w668077 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact w040003 (h a) ih

variable (Γ : Subgroup (w473129 D.n))

theorem w508809 (k : ℕ) : w212964 D Γ k 0 :=
  ⟨w668077 0, fun _ _ _ _ => by simp⟩

theorem w410737 : w212964 D Γ 0 (fun _ => 1) := ⟨w668077 1, fun _ _ _ _ => by simp⟩

theorem w114187 {k : ℕ} {f g : w295602 D.n ℝ → ℂ} (hf : w212964 D Γ k f) (hg : w212964 D Γ k g) : w212964 D Γ k (f + g) :=
  ⟨w040003 hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem w782807 {k : ℕ} (c : ℂ) {f : w295602 D.n ℝ → ℂ} (hf : w212964 D Γ k f) : w212964 D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact w171835 (w668077 c) hf.1

theorem w140307 {a b : ℕ} {f g : w295602 D.n ℝ → ℂ} (hf : w212964 D Γ a f) (hg : w212964 D Γ b g) : w212964 D Γ (a + b) (f * g) :=
  ⟨w171835 hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem w210126 {Γ' : Subgroup (w473129 D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : w295602 D.n ℝ → ℂ} (hf : w212964 D Γ k f) :
    w212964 D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem w605928 {M k : ℕ} {f : w295602 D.n ℝ → ℂ} : D.w387038 M k f ↔ w212964 D (D.w499190 M) k f := Iff.rfl

theorem w114690 (y : w295602 D.n ℝ) : v089970 (1 : w473129 D.n) y = y := by
  simp [v089970]

theorem w276679 (a b : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (a * b) y = v089970 a (v089970 b y) := by
  simp only [v089970, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem w427424 {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : v089970 γ '' D.X = D.X := by
  unfold w063846.w499190 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [w114690]
  | mul a b _ _ ha hb =>
    rw [show v089970 (a * b) = v089970 a ∘ v089970 b from funext (w276679 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc v089970 a⁻¹ '' D.X = v089970 a⁻¹ '' (v089970 a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← w276679, w114690]

theorem w213339 {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v089970 γ y ∈ D.X := by
  rw [← w427424 h]; exact ⟨y, hy, rfl⟩

end w965856

section w469223
variable {D : w063846} {M w : ℕ}

def w235734 (F : D.X × ℂ → ℂ) (t : ℂ) (y : w295602 D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem w340746 (r : w682062 D M w) : v688623 r = w235734 r.1 1 := rfl

def w154309 (D : w063846) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → w295602 D.n ℝ → ℂ),
  (∀ i, g i ∈ D.w414667) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem w488258 {F : D.X × ℂ → ℂ} (hF : F ∈ w682062 D M w) : w154309 D F := by
  unfold w682062 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => w668077 c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => w171835 (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem w153888 {F : D.X × ℂ → ℂ} (h : w154309 D F) (t : ℂ) : w235734 F t ∈ D.w414667 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.w414667 :=
    w428152 _ _ fun i => (w171835 (w668077 (t ^ e i)) (hg i) :)
  exact w717309 hs fun y hy => by simp [w235734, hy, hF]

theorem w215801 {F : D.X × ℂ → ℂ} (h : w154309 D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem w257714 (hI : D.w346320 D.X) : IsDomain (w682062 D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (w682062 D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : w682062 D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (w682062 D M w) := ⟨fun {a b} hab => by
    have ha := w488258 a.2
    have hb := w488258 b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (w153888 ha t).1 (w153888 hb t).1 (fun y hy => by
        have := congrArg (fun r : w682062 D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [w235734, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [w235734, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [w235734, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((w215801 ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((w215801 hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem w434103 (n : ℕ) : w398963 (⊤ : w508236 n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [w729349]; split_ifs <;> simp

theorem w377437 (h5 : F.w311857) (D : w063846) : D.w346320 D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w831843 : D.w496948 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [w434103]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ w831843).2.2.2.2.2.2.2.1
  have ws : D.v460018 ⊤ D.y₀ = D.X := by
    ext y; simp [w063846.v460018, w434103]
  rwa [ws] at h

theorem w091983 {Γ : Subgroup (w473129 D.n)} {k : ℕ} {r : w682062 D M w} :
    r ∈ w541248 M w Γ k ↔ ∃ f, w212964 D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold w541248 at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, w508809 Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, w445233⟩ := hy
      exact ⟨f + g, w114187 Γ hf hg, by funext p; simp [ex, w445233, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, w782807 Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem w425534 {Γ : Subgroup (w473129 D.n)} {j k : ℕ} {a b : w682062 D M w} (ha : a ∈ w541248 M w Γ j)
    (hb : b ∈ w541248 M w Γ k) : a * b ∈ w541248 M w Γ (j + k) := by
  obtain ⟨f, hf, w986238⟩ := w091983.1 ha
  obtain ⟨g, hg, w779527⟩ := w091983.1 hb
  refine w091983.2 ⟨f * g, by rw [mul_add]; exact w140307 Γ hf hg, ?_⟩
  funext p; simp [w986238, w779527, hat, pow_add]; try ring

theorem w027225 (Γ : Subgroup (w473129 D.n)) : (1 : w682062 D M w) ∈ w541248 M w Γ 0 :=
  w091983.2 ⟨fun _ => 1, by rw [mul_zero]; exact w410737 Γ, by funext p; simp [hat]⟩

theorem w439315 {k : ℕ} {f : w295602 D.n ℝ → ℂ} (hf : D.w387038 M (w * k) f) : hat D k f ∈ w682062 D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem w072045 : ⨆ k, w541248 M w (D.w499190 M) k = ⊤ := by
  have mul : ∀ a b : w682062 D M w, a ∈ ⨆ k, w541248 M w (D.w499190 M) k → b ∈ ⨆ k, w541248 M w (D.w499190 M) k →
      a * b ∈ ⨆ k, w541248 M w (D.w499190 M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, w425534 hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ w682062 D M w), (⟨F, hF⟩ : w682062 D M w) ∈ ⨆ k, w541248 M w (D.w499190 M) k := by
    intro F hF
    unfold w682062 at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (w091983.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, w541248 M w (D.w499190 M) k) c
        (Submodule.mem_iSup_of_mem 0 (w027225 (M := M) (w := w) (D.w499190 M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem w976729 {Γ : Subgroup (w473129 D.n)} (s : Finset ℕ) (v : ℕ → w682062 D M w) (w573381 : ∀ k, v k ∈ w541248 M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf w160708 using fun k => w091983.1 (w573381 k)
  intro k hk
  apply Subtype.ext
  rw [w160708 k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : w682062 D M w => r.1 (p.1, t)) h0
    simpa [w160708, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem w953579 {Γ : Subgroup (w473129 D.n)} (hΓ : Γ ≤ D.w499190 3) (k : ℕ) (r : w682062 D M w) :
    r ∈ w541248 M w Γ k ↔ w212964 D Γ (w * k) (v688623 r) ∧ r.1 = hat D k (v688623 r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := w091983.1 h
    have w621253 : ∀ y ∈ D.X, v688623 r y = f y := fun y hy => by simp [v688623, hy, e, hat]
    refine ⟨⟨w717309 hf.1 fun y hy => (w621253 y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [w621253 _ (w213339 (hΓ hγ) hy), w621253 y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, w621253 p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact w091983.2 ⟨v688623 r, h1, h2⟩

end w469223

theorem w355678 (h5 : F.w311857) : w343185 := fun D M w =>
  ⟨w257714 (w377437 h5 D), fun r => w153888 (w488258 r.2) 1, w072045, fun s v w573381 h0 => w976729 s v w573381 h0,
    fun Γ hΓ k r => w953579 hΓ k r⟩

end w581521.w873567
