module

public import P.M99512
import P.M29647
import P.M01774

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

def w354910 {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace w354910
variable {p : ℕ}
private theorem v832321 {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : w354910 (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem w167683 (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, v832321 c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : w354910 (p := p) := ⟨fun _ => c, w167683 c⟩
theorem w856779 (γ γ' : w354910 (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, v832321 (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : w354910 (p := p)) : w354910 (p := p) := ⟨_, w856779 γ γ'⟩
theorem w351821 (c : ℝ≥0) (γ : w354910 (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, v832321 (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : w354910 (p := p)) : w354910 (p := p) := ⟨_, w351821 c γ⟩
theorem w591715 (γ γ' : w354910 (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, v832321 C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def v412161 (γ γ' : w354910 (p := p)) : w354910 (p := p) := ⟨_, w591715 γ γ'⟩
def w747087 (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem w308271 [Fact p.Prime] (γ : w354910 (p := p)) :
    Measurable (fun μ => (w747087 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (w747087 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, v832321 (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold w747087 Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold w747087
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (w003241.v509008 (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def v365686 [Fact p.Prime] (γ : w354910 (p := p)) : w354910 (p := p) := ⟨_, w308271 γ⟩
def w929785 [Fact p.Prime] (γ : w354910 (p := p)) : w354910 (p := p) := γ.v365686.v412161 (γ.smul ((p + 1) / 2))
def w359030 [Fact p.Prime] (γ : w354910 (p := p)) : w354910 (p := p) := (γ.smul ((p + 1) / 2)).v412161 γ.v365686
def w617790 (γ : w354910 (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - w747087 p (γ.1 μ) μ) ^ 2 ∂m
end w354910
def w030636 (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | w354910.w747087 p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
structure w882689 (X : v287062 a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  w740982 : w354910 (p := p) → v287062 a
  add : ∀ γ γ' w570956 : w354910, (∀ μ, w570956.1 μ = γ.1 μ + γ'.1 μ) → (w740982 γ).w499469 (w740982 γ') (w740982 w570956)
  smul : ∀ (c : ℝ≥0) (γ γ' : w354910), (∀ μ, γ'.1 μ = c * γ.1 μ) → (w740982 γ').Eqv (c • w740982 γ)
  w360990 : ∀ γ γ', (w740982 γ).w087324 (w740982 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (w740982 (.const 1)).Eqv X
  w190132 : ∀ (I : Set ℝ) (γ : w354910), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (w740982 γ).w775541
namespace w882689
open v287062 w631581
variable {X : v287062 a} (B : w882689 X)
theorem v670676 (γ γ') : v874542 (B.w740982 γ) (B.w740982 γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem w721083 (l : ℝ≥0) : (B.w740982 (.const l)).Eqv (l • X) :=
  w104452 (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (w315389 B.one l)
theorem w499718 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem w835305 {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.w499718.mono h)
theorem v554432 (γ : w354910 (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.w499718.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem v154376 (γ γ' : w354910 (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.v554432 γ).integrable_mul (B.v554432 γ')
theorem w098403 (s t : ℝ) (γ γ' : w354910 (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * w087324 (B.w740982 γ) (B.w740982 γ) + t ^ 2 * w087324 (B.w740982 γ') (B.w740982 γ') -
      2 * s * t * w087324 (B.w740982 γ) (B.w740982 γ') := by
  have i := fun γ γ' => (B.v154376 γ γ').const_mul
  simp only [B.w360990, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem w451501 (γ γ' : w354910 (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    w087324 (B.w740982 γ) (B.w740982 γ) + w087324 (B.w740982 γ') (B.w740982 γ') - 2 * w087324 (B.w740982 γ) (B.w740982 γ') := by
  simpa using B.w098403 1 1 γ γ'
theorem w375710 (γ γ') :
    dist ((B.w740982 γ).f 0) ((B.w740982 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.w740982 γ).h 0) ((B.w740982 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [w991341 (B.v670676 γ γ'), and_self, w915120, B.w451501]
theorem w023928 {γ γ' : w354910} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.w740982 γ) (B.w740982 γ') := by
  refine w972591 (B.v670676 γ γ') (le_of_eq ?_)
  rw [← B.w451501]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem w107974 {γ γ' w570956 : w354910} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, w570956.1 μ = γ.1 μ + γ'.1 μ) :
    w499469 (B.w740982 γ) (B.w740982 γ') (B.w740982 w570956) :=
  w059087 (B.add γ γ' (.add γ γ') fun _ => rfl) (w759140 _) (w759140 _)
    (B.w023928 (B.w499718.mono fun μ hμ => (h μ hμ).symm))
theorem w353419 {c : ℝ≥0} {γ γ' : w354910} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.w740982 γ') (c • B.w740982 γ) :=
  w104452 (B.w023928 (γ' := γ.smul c) (B.w499718.mono h)) (B.smul c γ _ fun _ => rfl)
theorem v086543 {γ γ' : w354910} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.w740982 γ) (B.w740982 γ') :=
  ⟨B.w740982 (γ'.v412161 γ), B.w107974 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def w499190 (γ γ' : w354910 (p := p)) (i : ℕ) : M.F := (B.w740982 γ).f i ⊞₂ (B.w740982 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w397419 {A C : v287062 a} (h : v874542 A C) (i : ℕ) :
    w530770 (A.f i) (C.h i) = -w087324 A C := by rw [h.w959880 (w689043 i) (v107074 i)]; simp
theorem w410230 (γ γ' i) : w560912.w880964 (B.w499190 γ γ' i) (B.w499190 γ' γ i) := by
  have c := B.v670676 γ γ'
  have o := fun γ => (B.w740982 γ).w066619 (w689043 i) (d := e p i) (by simp)
  rw [w499190, w499190, w661912 ((B.w740982 γ').f i)]
  have k := c.w381038 (d := e p i) (w689043 i) (by simp) (v107074 i) (.inr ⟨1, by simp⟩)
  have k' := c.w569088 (d := e p i) (w689043 i) (by simp) (w689043 i) (.inr ⟨1, by simp⟩)
  exact (w710409 (o γ').symm (o γ) ((o γ').symm.w083920.1 k.symm)
    ((o γ').symm.w083920.1 k'.symm)).1
theorem w302125 (γ γ' i) : w225675 (B.w499190 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : w225675 ((B.w740982 γ).f i) = _ := (B.w740982 γ).w211348 (v107074 i)
  have hh : w225675 ((B.w740982 γ').h i) = _ := (B.w740982 γ').w944535 (w689043 i)
  rw [w499190, w909958, hf, hh, w397419 (B.v670676 γ γ'), ← w946482, ← w946482, B.w451501]
  ring
variable [IsAlgClosed K] (hM : M.v296260 = 1)
private def w578634 {b : w696799 (w921064 p) N} (Φ : v287062 a → v287062 b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, w499469 A C D → w499469 (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (w045255 : ∀ {A C}, v874542 A C → w087324 (Φ A) (Φ C) = w087324 A C)
    (w368210 : ∀ {A}, A.w775541 → (Φ A).w775541) : w882689 (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  w740982 γ := Φ (B.w740982 γ)
  add γ γ' w570956 h := sum (B.add γ γ' w570956 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  w360990 γ γ' := (w045255 (B.v670676 γ γ')).trans (B.w360990 γ γ')
  one := eqv B.one
  w190132 I γ h := w368210 (B.w190132 I γ h)
include hM in
theorem w364122 (i : w024512 a b) :
    ∃ B' : w882689 (X.w386463 i), B'.m = B.m ∧ ∀ γ, B'.w740982 γ = (B.w740982 γ).w386463 i :=
  ⟨B.w578634 (·.w386463 i) (fun h => ⟨congrArg i.w392085 h.1, congrArg i.w392085 h.2⟩)
    (fun h => ⟨(w592739 i).2 h.1, (congrArg i.w392085 h.2.1).trans (w127528 _ _ _ _),
      (congrArg i.w392085 h.2.2).trans (w127528 _ _ _ _)⟩)
    (w946453 i) (fun _ => w314965 i.hom (i.w553964 Unit) _ _) (w525410 hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem w326537 :
    ∃ B' : w882689 X.v757872, B'.m = B.m ∧ ∀ γ, B'.w740982 γ = (B.w740982 γ).v757872 :=
  ⟨B.w578634 (·.v757872) (fun h => ⟨by rw [w150260, w150260, h.2], by rw [w810725, w810725, h.1]⟩)
    (fun h => ⟨h.1.v757872, by rw [w150260, w150260, w150260, h.2.2],
      by rw [w810725, w810725, w810725, h.2.1]⟩)
    w539265 (fun {A C} h => by
      show w530770 (A.v757872.f 0) (C.v757872.f 0) = _
      rw [w150260, w150260]
      exact h.w317515 (w689043 0))
    (w775541.v757872 hM), rfl, fun _ => rfl⟩
include hM in
theorem w242266 (ι) :
    ∃ B' : w882689 (X.v163401 ι), B'.m = B.m ∧ ∀ γ, B'.w740982 γ = (B.w740982 γ).v163401 ι :=
  ⟨B.w578634 (·.v163401 ι)
    (fun h => ⟨by rw [w832055, w832055]; exact h.F (v107074 (ι 0)),
      by rw [w121323, w121323]; exact h.H (w689043 (ι 0))⟩)
    (fun h => ⟨h.1.v163401 ι, by rw [w832055, w832055, w832055]; exact h.F (v107074 (ι 0)),
      by rw [w121323, w121323, w121323]; exact h.H (w689043 (ι 0))⟩)
    (fun c A => w041521 c A ι)
    (fun {A C} h => by
      show w530770 ((A.v163401 ι).f 0) ((C.v163401 ι).f 0) = _
      rw [w832055, w832055]
      exact h.w418773 (v107074 (ι 0)))
    (w775541.v163401 hM · ι), rfl, fun _ => rfl⟩
def map (i : w024512 a b) : w882689 (X.w386463 i) := (B.w364122 hM i).choose
def v757872 : w882689 X.v757872 := (B.w326537 hM).choose
def v163401 (ι : ℕ ↪ ℕ) : w882689 (X.v163401 ι) := (B.w242266 hM ι).choose
@[simp] theorem w708289 (i : w024512 a b) : (B.map hM i).m = B.m := (B.w364122 hM i).choose_spec.1
@[simp] theorem w448779 (i : w024512 a b) (γ) : (B.map hM i).w740982 γ = (B.w740982 γ).w386463 i :=
  (B.w364122 hM i).choose_spec.2 γ
@[simp] theorem w623727 : (B.v757872 hM).m = B.m := (B.w326537 hM).choose_spec.1
@[simp] theorem w816955 (γ) : (B.v757872 hM).w740982 γ = (B.w740982 γ).v757872 :=
  (B.w326537 hM).choose_spec.2 γ
@[simp] theorem w049227 (ι) : (B.v163401 hM ι).m = B.m := (B.w242266 hM ι).choose_spec.1
@[simp] theorem w854781 (ι γ) : (B.v163401 hM ι).w740982 γ = (B.w740982 γ).v163401 ι :=
  (B.w242266 hM ι).choose_spec.2 γ
end w882689
end w357961.w080701
