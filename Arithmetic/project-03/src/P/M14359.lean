module

public import P.M84529
import P.M75643

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w775528
set_option linter.unusedSectionVars false
section Hom
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
include hφ in
theorem w327541 (x : w775528 Λ M) : w738137 Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, w378811.w743480 φ hφ h⟩
def hom : w775528 Λ M →o w775528 Λ N := ⟨fun x => ⟨_, w327541 φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem w806261 (x : w775528 Λ M) : val (hom φ hφ x) = val x := hφ _
theorem w400185 : hom φ hφ (⊤ : w775528 Λ M) = ⊤ :=
  w775528.ext fun s => (congrArg (φ.app Unit) (w040380 s)).trans (φ.w922136.trans (w040380 s).symm)
theorem w646605 (x y : w775528 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine w919496.w088851 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [w806261]
  exact tendsto_nhds_unique (v691101 _ _)
    ((v691101 x y).congr fun s => ((congrArg val (φ.w102243 _ _)).symm.trans (hφ _)).symm)
theorem w645784 (x y : w775528 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (w919496.w088851 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := w919496.w391512 (hom φ hφ x) (hom φ hφ y)
  rw [← w646605, w806261, w806261, w806261] at this
  rw [w806261]
  linarith [w919496.w391512 x y]
theorem w642733 (x : w775528 Λ M) : v201174 (hom φ hφ x) ≤ v201174 x :=
  w378811.w350803 fun _ _ 𝔟 h => ⟨_, w378811.w743480 φ hφ h, (𝔟.w970104 φ hφ).2.2.le⟩
private theorem w646785 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.w970104 φ hφ).2.1.2 h) :=
  w775528.ext fun s => (w378811.w322333 φ hφ 𝔟 f s).symm
theorem w199524 (s : OnePoint K) (z : M.F) (x : w775528 Λ M) : v748064 s (w322504.w842033 φ hφ z) (hom φ hφ x) = v748064 s z x := by
  simpa using w378811.w004703 (hom φ hφ).monotone (w806261 φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [w646785, w176096, w378811.w322718, one_mul]) x
end Hom
section w756787
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem w331668 (x : w775528 Λ M) : w738137 Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, w378811.w451882 γ h⟩
def w023899 (x : w775528 Λ M) : w775528 Λ M := ⟨fun s => x.1 (γ • s), w331668 γ x⟩
def w091073 : w775528 Λ M ≃o w775528 Λ M where
  toFun := w023899 γ
  invFun := w023899 γ⁻¹
  left_inv x := w775528.ext fun s => by simp [w023899]
  right_inv x := w775528.ext fun s => by simp [w023899]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [w023899] using this, fun h s => h _⟩
theorem w353860 (x : w775528 Λ M) : val (w091073 γ x) = val x := w415611 _ x
theorem w496410 (x : w775528 Λ M) : v201174 (w091073 γ x) = v201174 x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : w775528 Λ M), v201174 (w091073 γ x) ≤ v201174 x := fun γ x =>
    w378811.w350803 fun _ _ 𝔟 h => ⟨_, w378811.w451882 γ h, (𝔟.w015572 _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg v201174 ((w091073 γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem w332658 (s : OnePoint K) (z : M.F) (x : w775528 Λ M) : v748064 s z (w091073 γ x) = v748064 (γ • s) z x := by
  refine (w378811.w004703 (w091073 γ).monotone (w353860 γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : w091073 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.w091073 (w378811.v224228 Λ f γ)) ((𝔟.w015572 _).2.1.2 h) :=
    w775528.ext fun s => (w378811.w180342 γ 𝔟 f s).symm
  rw [e, w176096, w378811.w275483, one_mul]
end w756787
theorem w479282 (x : w775528 Λ M) : w738137 Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, w378811.w611913 h⟩
theorem w472459 (x : w775528 Λ M) : w738137 Λ fun s => x.1 (Λ.v485831 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, w378811.w995952 h⟩
def w702110 (x : w775528 Λ M) : w775528 Λ M := ⟨fun s => x.1 (Λ.up 1 s), w479282 x⟩
def w371474 (x : w775528 Λ M) : w775528 Λ M := ⟨fun s => x.1 (Λ.v485831 1 s), w472459 x⟩
def v254319 : w775528 Λ M ≃o w775528 Λ M where
  toFun := w702110
  invFun := w371474
  left_inv x := w775528.ext fun s => by simp [w702110, w371474, w143928.w463702]
  right_inv x := w775528.ext fun s => by simp [w702110, w371474, w143928.w447324]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.v485831 1 s)
    simpa [w702110, w143928.w463702] using this, fun h s => h _⟩
theorem w836051 (x : w775528 Λ M) (s : OnePoint K) : (v254319 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem w160725 (x : w775528 Λ M) : val (v254319 x) = val x := w415611 _ x
theorem w752959 (x : w775528 Λ M) : v201174 (v254319 x) = Λ.q * v201174 x := by
  rw [← one_mul (v201174 (v254319 x)), ← Nat.cast_one]
  refine le_antisymm (w378811.w965497 one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, w378811.w611913 h, ?_⟩)
    (w378811.w965497 Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.w101167 Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [w836051, w143928.w463702] using w378811.w995952 h
  · rw [w378811.w396510, Nat.cast_one, one_mul]
private theorem w277431 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) :
    v254319 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.w101167 Λ).2.1.2 h) :=
  w775528.ext fun s => (w378811.w520219 𝔟 f s).symm
theorem w079398 (s : OnePoint K) (z : M.F) (x : w775528 Λ M) :
    v748064 s ((Λ.q : ℝ≥0) • z) (v254319 x) = Λ.q * v748064 (Λ.up 1 s) z x :=
  w378811.w004703 v254319.monotone w160725 Λ.q.cast_nonneg (fun f 𝔟 h => by rw [w277431, w176096, w378811.w735274]) x
section w976979
variable {N : w322504.{0} K} (d : w322504.w976979 M N)
theorem w209083 : ∃ F : w775528 Λ M →o w775528 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => w919496.v560712 ((F x).1 s) (d.w779923 Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using w378811.w174647 (Λ := Λ) d
  refine ⟨⟨F, fun x y h => w378811.w560047 (hF x) (hF y) fun s => (d.w779923 Unit).monotone (h s)⟩,
    fun x => w378811.w582290 (hF x) fun s => (d.w554937 Unit _).trans (w415611 s x),
    w378811.w794871 (hF ⊤) ?_, hF⟩
  simp only [w040380, d.w572680, w919496.w445792, tendsto_const_nhds]
def w954380 : w775528 Λ M →o w775528 Λ N := (w209083 d).choose
theorem w453174 (x : w775528 Λ M) : val (w954380 d x) = val x := (w209083 d).choose_spec.1 x
theorem w784232 : w954380 d (⊤ : w775528 Λ M) = ⊤ := (w209083 d).choose_spec.2.1
theorem w336484 (x : w775528 Λ M) :
    Tendsto (fun s => w919496.v560712 ((w954380 d x).1 s) (d.w779923 Unit (x.1 s))) cofinite (𝓝 0) :=
  (w209083 d).choose_spec.2.2 x
theorem w903238 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) :
    w954380 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.w954380 d) (𝔟.w829260 d h).1 :=
  w378811.w794871 (w336484 d _) (w378811.w897847 d h f)
theorem w977251 (x : w775528 Λ M) : v201174 (w954380 d x) ≤ v201174 x := by
  refine w378811.w350803 fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.w829260 d h.1
  have w305471 := (w898529 x (gen Λ f 𝔟 h.1) ε).2 h.2
  have w040689 := (w919496.w446086 (w954380 d).monotone (w453174 d) x (gen Λ f 𝔟 h.1)).trans w305471
  rw [w903238] at w040689
  exact ⟨𝔟.w954380 d, ⟨fin, (w898529 (w954380 d x) (gen Λ f _ fin) ε).1 w040689⟩, le⟩
end w976979
end w775528
end w904492
end w357961
