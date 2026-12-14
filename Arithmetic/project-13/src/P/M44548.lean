module

public import P.M39365
public import P.M33961
import P.M95957

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701 w307823
variable {K : Type} [Field K] {M M' : w322504.{0} K} {X : Type} [MeasurableSpace X]

def w949109 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem w949109.w452713 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : w949109 p D f) (a : ℝ) : f (v040221 p D a) = f a :=
  w047138 hf a

def w816164.v286093 (N : w816164 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, w481656 f → w949109 p D f → w633124 (N.v688623 f) y y (c / (p : ℝ) ^ D)

namespace w816164.v286093
variable {N N' : w816164 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem w574338 (h : N.w746031 y) : N.v286093 p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact w633124.w480367 fun a => w522434 (h a) f
theorem mono (h : N.v286093 p D c y) (hc : c ≤ c') : N.v286093 p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem v480196 (h : N.v286093 p D c y) : N.v480196.v286093 p D c y := fun f hf hp => by
  rw [w988799]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.v286093 p D c y) (h' : N.v286093 p D c' y') : N.v286093 p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem w305471 (h : N.v286093 p D c y) (h' : w623087 y y' (c' / (p : ℝ) ^ D)) : N.v286093 p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).w442605 h'.symm).w397566 h').mono (le_of_eq (by ring))
theorem v791575 (h : N.v286093 p D c y) {u : (v879065 M)ˣ} (hu : N.w697109 u.1) : N.v286093 p D c (w287216 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem v274980 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) : (N.map h).v286093 p D c (w169362 h y) ↔ N.v286093 p D c y := by
  simp only [w816164.v286093, ← w196339, w232054]
theorem v193183 (hy : N'.w746031 y) (h₁ : N'.w746031 N.up) (h₂ : N'.w746031 N.w807418) (h : N.v286093 p D c (y ⊞₂ N'.up)) :
    N.v286093 p D c y :=
  fun f hf hp => (h f hf hp).v193183 N'.w224517 hy hy (w233240.1 (w961386 h₁ h₂ f)).2
end w816164.v286093

section Cell
variable {C : w420018 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : w509382 C h₁) (H₂ : w509382 C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem w509382.add : w509382 C (h₁ + h₂) := ⟨H₁.w766448.add H₂.w766448, H₁.mem.add H₂.mem⟩
include H₁ in
theorem w509382.mul (a : ℝ) : w509382 C fun x => a * h₁ x := ⟨H₁.w766448.const_mul a, H₁.mem.const_mul a⟩
theorem w796761 (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y) {φ : ℝ × ℝ → K} (hφ : w481656 φ)
    (p₁ : ∀ b, w949109 p D fun a => φ (a, b)) (p₂ : ∀ a, w949109 p D fun b => φ (a, b)) :
    w633124 (w571012 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (w481656 f ∧ w949109 p D f) ∧ (w481656 g ∧ w949109 p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : w481656 (1 : ℝ → K) ∧ w949109 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, w481656 f ∧ w949109 p D f → w481656 g ∧ w949109 p D g → w481656 (f * g) ∧ w949109 p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      w481656 (T.indicator (1 : ℝ → K) ∘ v040221 p D) ∧ w949109 p D (T.indicator (1 : ℝ → K) ∘ v040221 p D) :=
    fun T hT => ⟨(w481656.v371112 hT).comp (w622362 p D),
      fun a => congrArg (T.indicator 1) (w295067 p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (v040221 p D (h₁ x), v040221 p D (h₂ x)) :=
    funext fun x => (((p₁ _).w452713 _).trans ((p₂ _).w452713 _)).symm
  rw [e]
  refine w263713 (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.w766448).map₂ (hg.1.comp H₂.w766448) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [w409202 (hf.1.comp H₁.w766448) (hg.1.comp H₂.w766448), ← w668163 H₁ hf.1, ← w668163 H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (w593591 S)) (w049869 fun T hT => ?_)
      (w049869 fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem w561151 (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y) : (w094551 (H₁.add H₂)).v286093 p D (c + c') y := by
  intro f hf hp
  rw [w668163 _ hf]
  have hφ : w481656 fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, w949109 p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, w949109 p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := w796761 H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem w950161 (hp : p ≠ 0) (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y) (t : Kˣ) :
    w623087 (w287216 ((w094551 (H₁.add H₂)).tor p D t) • y) (w287216 ((w094551 H₁).tor p D t * (w094551 H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (w037675 p D (q.1 + q.2) - w037675 p D q.1 - w037675 p D q.2)
  have hψ : w481656 ψ := (w481656.v902640 ((((w064203 p D).comp measurable_add).sub
    ((w064203 p D).comp measurable_fst)).sub ((w064203 p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, w949109 p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, w126143 hq, w126143 hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, w949109 p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, w126143 hq, w126143 hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => w796761 H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : w481656 fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.w766448.prodMk H₂.w766448)
  have tor : w481656 fun a => (t : K) ^ w037675 p D a := (w117665 p D).map ((t : K) ^ ·)
  set T := (w094551 H₁).tor p D t * (w094551 H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (w094551 (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = w571012 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [w816164.w808315]
    rw [w668163 _ tor, w668163 _ tor, w668163 _ tor, ← w409202 (tor.comp H₁.w766448) (tor.comp H₂.w766448),
      ← w409202 (by exact (tor.comp H₁.w766448).map₂ (tor.comp H₂.w766448) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine w623087.smul _ (w117696.2 ?_)
  rw [w519623 hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem w546948 (hp : p ≠ 0) (e : ℕ) (F : (w094551 (H₁.mul ((p : ℝ) ^ e))).v286093 p D c y) :
    (w094551 H₁).v286093 p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : w481656 (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [w668163 _ hg, e₁] at h
  rw [w668163 _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem w191846 (p : ℕ) [Fact p.Prime] [CharP K p] {N : w816164 M} {y : M.F}
    (h : ∀ j i : ℕ, w633124 (N.v688623 fun a => w615494 K (-1) (-1) i (w037675 p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.v286093 p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), w481656 (g ∘ w037675 p j) := fun j g => (w117665 p j).map g
  rw [show f = f ∘ v040221 p D from funext fun a => (hper.w452713 a).symm]
  refine w263713 (S := w265994 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (w533974 (by omega) D) ?_ ?_
    (w780361 hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = w615494 K (-1) (-1) i ∘ w037675 p (D + k)}
  refine (w648243 (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, w734129⟩ := w978511 p k hg
    have e : g ∘ w037675 p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • w615494 K (-1) (-1) i ∘ w037675 p (D + k) :=
      funext fun a => by simp [w734129]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def w509634 (N : w816164 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.v286093 p D c (y D i)
namespace w509634
variable {N N' : w816164 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem w574338 (h : ∀ D i, N.w746031 (y D i)) : w509634 N p y :=
  ⟨0, .of_forall fun D i => .w574338 (h D i)⟩
theorem v480196 (h : w509634 N p y) : w509634 N.v480196 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).v480196
theorem box (h : w509634 N p y) (h' : w509634 N p y') : w509634 N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem w051283 (h : w509634 N p y) (h' : w249114 p y y') : w509634 N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).w305471 (hD.2 i)⟩
theorem v791575 (h : w509634 N p y) {u : ℕ → ι → (v879065 M)ˣ} (hu : ∀ D i, N.w697109 (u D i).1) :
    w509634 N p fun D i => w287216 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).v791575 (hu D i)
theorem comp (h : w509634 N p y) (f : ℕ → ι' → ι) : w509634 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem w932081 {J : Type} [Finite J] (f : ι → J) (h : ∀ j, w509634 N p fun D (i : {i // f i = j}) => y D i) :
    w509634 N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end w509634

end w357961.w560388
