module

public import P.M47207

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w714229
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

section w397902
variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') {d : v954643 p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem w499718 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem w897326 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((w499718 h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := w897326 (hγ.mul hγ') h
include hd
include hγ' in
theorem w477003 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.w477003 hγ hγ' ((w499718 B.w122488).mono h) hd
theorem w505569 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [w477003 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.w306921 hγ 0 hd, w903466.v720974]
include hγ' in
theorem w153329 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := v154376 hγ hγ B.w122488
  have i₂ := v154376 hγ' hγ' B.w122488
  have i₃ := (v154376 hγ hγ' B.w122488).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [v758105, ← w206583, ← w206583, B.w418773 hγ hγ hd, B.w418773 hγ' hγ' hd, B.w418773 hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((w499718 B.w122488).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end w397902

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
theorem w036414 (h : s ≠ t) : ∃ 𝒦 : Set M.F, w062227 𝒦 ∧ ∀ γ, w485894 p γ → v957874 B γ s ∈ 𝒦 ∧ v957874 B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := w871280 _ (w985597 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.w084757 _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def v427928 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem w101979 (t : OnePoint (ZMod p)) : v427928 t ≠ t := by induction t <;> simp [v427928]
include hγ
theorem w849428 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.w306921 hγ c (v107074 0), B.w306921 hγ c (v107074 1), w658576]
include hγ'
theorem w858780 {β β'} (hβ : w485894 p β) (hβ' : w485894 p β') (h : s ≠ t) :
    v957874 B γ s ⊞₂ v957874 B γ' t ⊞₂ (v957874 B β s ⊞₂ v957874 B β' t) = v957874 B (γ + β) s ⊞₂ v957874 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := w036414 B h
  rw [flat.w593003 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.w793539 hγ hβ (w888454 s), ← B.w793539 hγ' hβ' (w888454 t)]
theorem w396273 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := w101979 (p := p) OnePoint.infty
  rw [(w893107 B (hγ.add hγ') h).1, (w893107 B hγ h).1, (w893107 B hγ' h).1, w858780 B hγ hγ hγ' hγ' h]
theorem w350822 (t) : w530770 (v957874 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := w036414 B (w101979 t)
  rw [(w893107 B hγ' (w101979 t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    w133424 B hγ hγ', w133424 B hγ hγ']
  simp [(w101979 t).symm]
theorem w220261 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := w153329 B hγ hγ' (v107074 0) hε h
  have h₁ := w153329 B hγ hγ' (v107074 1) hε h
  exact (w933315 _ _ _ _).trans (by linarith)
end Frame

def w387106 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, w485894 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, w485894 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (v957874 B b t, hyp B b (v427928 t))}
theorem v612185 (σ : ℝ → OnePoint (ZMod p)) : w063982 (w387106 B σ) where
  w224517 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [w816516 B ha, B.w224517 hb (w155416 _) (w214073 (w101979 t))]
  w990904 := by
    have ne := w101979 (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(w893107 B ha ne).1, (w893107 B ha ne).2]
        exact ⟨w478944.box (w816516 B ha') (w770024 B ha' ha _).2.1 (w770024 B ha' ha _).2.1,
          w478944.box (w816516 B ha') (w770024 B ha' ha _).2.2 (w770024 B ha' ha _).2.2⟩
      · have o := B.w224517 hb' (w155416 _) (w214073 (w101979 t'))
        have k := w353390 o (w816516 B ha) (((w816516 B ha).w584887 _).2 (w770024 B ha hb' t').2.1)
          (((w816516 B ha).w584887 _).2 (w770024 B ha hb' (v427928 t')).2.2)
        exact ⟨(o.w584887 _).1 k.1, (o.w584887 _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(w770024 B ha' hb t).2.1, (w770024 B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [w478944, w133424 B hb hb', w184793 B hb hb', w076149 B hb hb', w044525 (hyp B b _) (v957874 B b' t),
          w184793 B hb' hb, (w101979 t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have w918091 : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [w478944, w428762 B hb hb' h0, w044525 (hyp B b _) (v957874 B b' t'), w428762 B hb' hb w918091]
theorem w868300 {B : w052702 p M} {y : M.F} (h : B.w543273 y) (σ) : w743117 (w387106 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(w535379 ha h).w770024 ha, (w535379 hb h).w194761 hb (w101979 t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ w381257 Finset.univ fun t => v957874 B (b t) t
def v569417 (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure w077896 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : w485894 p a
  w938749 : ∀ t, w485894 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace w077896
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : w077896 σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem w507225 : V B a ∈ w615998 (w387106 B σ) := (v612185 B σ).v509008 (.inl ⟨a, h.base, rfl⟩)
theorem w568194 (t) : v957874 B (b t) t ∈ w615998 (w387106 B σ) :=
  (v612185 B σ).v509008 (.inr ⟨b t, t, h.w938749 t, h.supp t, rfl⟩)
theorem v509008 : field B a b ∈ w615998 (w387106 B σ) :=
  (v612185 B σ).w087394.box _ (h.w507225 B) _ ((v612185 B σ).w087394.w298875 fun t _ => h.w568194 B t)
theorem w861004 (h' : w077896 σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (v612185 B σ).w087394
  rw [field, field, field, flat.w593003 (h.w507225 B) (flat.w298875 fun t _ => h.w568194 B t) (h'.w507225 B)
    (flat.w298875 fun t _ => h'.w568194 B t), w396273 B h.base h'.base,
    ← flat.w761187 (fun t _ => h.w568194 B t) fun t _ => h'.w568194 B t]
  exact congrArg _ (w660159 fun t _ => B.w793539 (h.w938749 t) (h'.w938749 t) (w888454 t))
theorem w087432 {y : M.F} (hy : B.w543273 y) : w530770 y (field B a b) = 0 := by
  have cone := (v612185 B σ).w726285 (w868300 hy σ)
  have w263977 : ∀ γ, w485894 p γ → ∀ t, w530770 y (v957874 B γ t) = 0 := fun γ hγ t => (hy.w740982 hγ).1 _ (w888454 t)
  refine (cone.box _ ⟨h.w507225 B, ?_⟩ _ (cone.w381257 fun t _ => ⟨h.w568194 B t, w263977 _ (h.w938749 t) t⟩)).2
  have pos := w535379 h.base hy
  have pair := w893107 B h.base (w101979 OnePoint.infty)
  have h₁ : 0 ≤ w530770 y (V B a) := pair.1 ▸ w722039 (pos _).1 (pos _).1
  have h₂ : 0 ≤ w530770 y (V' B a) := pair.2 ▸ w722039 (pos _).2 (pos _).2
  linarith [(w816516 B h.base).w572674 y]
open Classical in
theorem w258194 (hst : s ≠ t) : field B a b = v957874 B (a + b s) s ⊞₂ v957874 B (a + b t) t ⊞₂
    w381257 ((Finset.univ.erase s).erase t) fun u => v957874 B (b u) u := by
  have flat := (v612185 B σ).w087394
  rw [field, flat.w540025 hst (h.w568194 B), ← flat.v084743 (h.w507225 B)
    (flat.box _ (h.w568194 B s) _ (h.w568194 B t)) (flat.w298875 fun u _ => h.w568194 B u),
    (w893107 B h.base hst).1, w858780 B h.base h.base (h.w938749 s) (h.w938749 t) hst]
theorem w609085 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = v957874 B (a + b s) s ⊞₂ v957874 B (a + b t) t := by
  rw [h.w258194 B hst, w728385, w360789]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact w505569 B (h.w938749 u) (w888454 u) (h0 u hu.2.1 hu.1)
theorem w950804 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ v957874 B (b s) s := by
  rw [field, (v612185 B σ).w087394.w191323 (u := fun t => v957874 B (b t) t) (Finset.mem_univ s) (h.w568194 B s)
    fun u _ hu => w505569 B (h.w938749 u) (w888454 u) (h0 u hu)]
theorem w088170 {σ'} (h' : w077896 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (w933315 _ _ _ _).trans (add_le_add (w220261 B h.base h'.base hε ha) ((w121177 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => w153329 B (h.w938749 t) (h'.w938749 t) (w888454 t) hε (hb t)
theorem v624374 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => v569417 (a μ) fun t => b t μ) m :=
  ((v154376 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((v154376 (h.w938749 t) h.base hm).const_mul 2).add (v154376 (h.w938749 t) (h.w938749 t) hm))
theorem w425445 : w225675 (field B a b) ^ 2 = ∫ μ, v569417 (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (v612185 B σ).w087394
  have mem := fun t (_ : t ∈ Finset.univ) => h.w568194 B t
  have w093824 : w530770 (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (w893107 B h.base (w101979 OnePoint.infty)).1
    have add := w478944.w772878 (w816516 B h.base) (w770024 B h.base h.base (v427928 OnePoint.infty)).2.1
      (w770024 B h.base h.base OnePoint.infty).2.1
    rw [← pair, w044525 _ (v957874 B a _), w044525 _ (v957874 B a _), w350822 B h.base h.base,
      w350822 B h.base h.base] at add
    rw [add, two_mul]
  have w169090 : ∀ t, w530770 (w381257 Finset.univ fun u => v957874 B (b u) u) (v957874 B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [w044525 _ (v957874 B (b t) t), flat.w667358 (h.w568194 B t) mem, w133424 B (h.w938749 t) (h.w938749 _)]
  have w776725 : ∀ t, w530770 (V B a) (v957874 B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [w044525, w350822 B (h.w938749 t) h.base]
  have i₁ := (v154376 h.base h.base B.w122488).const_mul 2
  have i₂ := fun t => (v154376 (h.w938749 t) h.base B.w122488).const_mul 2
  have i₃ := fun t => v154376 (h.w938749 t) (h.w938749 t) B.w122488
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, w909958, ← w206583, ← w206583, w093824, flat.w667358 (flat.w298875 mem) mem,
    flat.w667358 (h.w507225 B) mem]
  simp only [w169090, w776725, v569417]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end w077896

end w357961.w080701.w714229
