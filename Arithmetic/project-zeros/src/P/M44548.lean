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

def w816164.v286093 (N : w816164 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, w481656 f → w949109 p D f → w633124 (N.v688623 f) y y (c / (p : ℝ) ^ D)

namespace w816164.v286093
variable {N N' : w816164 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem w574338 (h : N.w746031 y) : N.v286093 p D 0 y := fun f _ _ =>
    by simpa using w633124.w480367 fun a => w816164.w522434 (n := N) (h a) f
theorem mono (h : N.v286093 p D c y) (hc : c ≤ c') : N.v286093 p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem v480196 (h : N.v286093 p D c y) : N.v480196.v286093 p D c y := fun f hf hp => by
  rw [w816164.w988799]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.v286093 p D c y) (h' : N.v286093 p D c' y') : N.v286093 p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem w305471 (h : N.v286093 p D c y) (h' : w623087 y y' (c' / (p : ℝ) ^ D)) : N.v286093 p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).w397566 h').w442605 h'.symm using 1
  ring
theorem v791575 (h : N.v286093 p D c y) {u : (v879065 M)ˣ} (hu : N.w697109 u.1) : N.v286093 p D c (w287216 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem v274980 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) : (N.map h).v286093 p D c (w169362 h y) ↔
    N.v286093 p D c y := by simp only [w816164.v286093, ← w816164.w196339, w232054]
theorem v193183 (hy : N'.w746031 y) (h₁ : N'.w746031 N.up) (h₂ : N'.w746031 N.w807418) 
    (h : N.v286093 p D c (y ⊞₂ N'.up)) : N.v286093 p D c y := fun f hf hp =>
  (h f hf hp).v193183 N'.w224517 hy hy (w816164.w233240.1 (w816164.w961386 (n := N') (m := N) h₁ h₂ f)).2
end w816164.v286093

section Cell
variable {C : w420018 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : w509382 C h₁) (H₂ : w509382 C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem w509382.add : w509382 C (h₁ + h₂) := ⟨H₁.w766448.add H₂.w766448, H₁.mem.add H₂.mem⟩
include H₁ in
theorem w509382.mul (a : ℝ) : w509382 C fun x => a * h₁ x := ⟨H₁.w766448.const_mul a, H₁.mem.const_mul a⟩
theorem w796761 (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : w481656 φ) (p₁ : ∀ b, w949109 p D fun a => φ (a, b))
    (p₂ : ∀ a, w949109 p D fun b => φ (a, b)) :
    w633124 (w571012 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : w481656 (1 : ℝ → K) ∧ w949109 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have w398963 : ∀ T : Set ℝ, MeasurableSet T → w481656 (T.indicator (1 : ℝ → K) ∘ v040221 p D) ∧ w949109 p D
      (T.indicator (1 : ℝ → K) ∘ v040221 p D) :=
    fun T hT => ⟨(w481656.v371112 hT).comp (w622362 p D), (w295067 p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (v040221 p D (h₁ x), v040221 p D (h₂ x)) from
    funext fun x => (w047138 (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (w047138 (f := fun a => φ (a, v040221 p D (h₂ x))) (p₁ _) _).symm]
  refine w263713
    (S := {F | ∃ f g : ℝ → K, w481656 f ∧ w949109 p D f ∧ w481656 g ∧ w949109 p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (w049869 fun T hT =>
        ⟨T.indicator 1 ∘ v040221 p D, 1, (w398963 T hT).1, (w398963 T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => v040221 p D (h₁ x)).trans (mul_one _).symm⟩)
      (w049869 fun T hT =>
        ⟨1, T.indicator 1 ∘ v040221 p D, one.1, one.2, (w398963 T hT).1, (w398963 T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => v040221 p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, w605533, rfl⟩ _ ⟨f', g', hf', pf', hg', w863533, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (w605533 a) (w863533 a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.w766448).map₂ (hg.comp H₂.w766448) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, w605533, rfl⟩
    rw [w409202 (hf.comp H₁.w766448) (hg.comp H₂.w766448), ← w668163 H₁ hf, ← w668163 H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg w605533)
theorem w561151 (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y) :
    (w094551 (H₁.add H₂)).v286093 p D (c + c') y := fun f hf hp => by
  rw [w668163 _ hf]
  exact w796761 H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem w950161 (hp : p ≠ 0) (F₁ : (w094551 H₁).v286093 p D c y) (F₂ : (w094551 H₂).v286093 p D c' y)
    (t : Kˣ) :
    w623087 (w287216 ((w094551 (H₁.add H₂)).tor p D t) • y)
      (w287216 ((w094551 H₁).tor p D t * (w094551 H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => w037675 p D (q.1 + q.2) - w037675 p D q.1 - w037675 p D q.2
  have w302158 : w481656 e := (((w117665 p D).comp (measurable_fst.add measurable_snd)).map₂
    ((w117665 p D).comp measurable_fst) (· - ·)).map₂
    ((w117665 p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, w633124 (w571012 C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => w796761 H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (w302158.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, w126143 hq, w126143 hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, w126143 hq, w126143 hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : w481656 f := (w302158.comp (H₁.w766448.prodMk H₂.w766448)).map (t ^ ·)
  have s : w481656 fun a => (t : K) ^ w037675 p D a := (w117665 p D).map _
  set T := (w094551 H₁).tor p D t * (w094551 H₂).tor p D t
  set T₀ := (w094551 (H₁.add H₂)).tor p D t
  have s2 : w481656 ((fun a => (t : K) ^ w037675 p D a) ∘ h₁ * (fun a => (t : K) ^ w037675 p D a) ∘ h₂) :=
    (s.comp H₁.w766448).map₂ (s.comp H₂.w766448) (· * ·)
  have key : T₀.1 = T.1 * w571012 C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, w816164.w808315, w668163 _ s]
    rw [← w409202 (s.comp H₁.w766448) (s.comp H₂.w766448),
      ← w409202 s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (v879065 M)ˣ := T⁻¹ * T₀
  have hu : u.1 = w571012 C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (w117696.2 ⟨?_, ?_⟩).smul (w287216 T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact w519623 hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem w546948 (hp : p ≠ 0) (e : ℕ) (F : (w094551 (H₁.mul ((p : ℝ) ^ e))).v286093 p D c y) :
    (w094551 H₁).v286093 p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : w481656 fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [w668163 _ hs] at g
  rw [w668163 _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem w191846 (p : ℕ) [Fact p.Prime] [CharP K p] {N : w816164 M} {y : M.F}
    (h : ∀ j i : ℕ, w633124 (N.v688623 fun a => w615494 K (-1) (-1) i (w037675 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.v286093 p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ v040221 p D from funext fun a => (w047138 hper a).symm]
  refine w263713 (S := w265994 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (w533974 hp.ne_zero D)
    ?_ ?_ (w780361 hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (w117665 _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, w734129⟩ := w978511 p k hg
  refine (w648243
    (S := {F | ∃ i < p ^ k, F = fun a => w615494 K (-1) (-1) i (w037675 p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (w117665 _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ w037675 p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => w615494 K (-1) (-1) i (w037675 p (D + k) a) from funext fun a => by simp [w734129]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def w509634 (N : w816164 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.v286093 p D c (y D i)
namespace w509634
variable {N N' : w816164 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem w574338 (h : ∀ D i, N.w746031 (y D i)) : w509634 N p y := ⟨0, .of_forall fun D i =>
    w816164.v286093.w574338 (h D i)⟩
theorem v480196 (h : w509634 N p y) : w509634 N.v480196 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).v480196
theorem box (h : w509634 N p y) (h' : w509634 N p y') : w509634 N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem w051283 (h : w509634 N p y) (h' : w249114 p y y') : w509634 N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).w305471 (hD.2 i)⟩
theorem v791575 (h : w509634 N p y) {u : ℕ → ι → (v879065 M)ˣ} (hu : ∀ D i, N.w697109 (u D i).1) :
    w509634 N p fun D i => w287216 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).v791575 (hu D i)
theorem comp (h : w509634 N p y) (f : ℕ → ι' → ι) : w509634 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem w932081 {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, w509634 N p fun D (i : {i // f i = j}) => y D i) : w509634 N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end w509634

end w357961.w560388
