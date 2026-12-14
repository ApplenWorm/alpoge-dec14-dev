module

public import P.M47207

import P.M88222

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
theorem w499718 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem w897326 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact w499768.w110748 h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact w499768.w110748 h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem w477003 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  w052702.w477003 B hγ hγ' ((w499718 (w052702.w122488 B)).mono fun μ hμ => h μ hμ) hd

theorem w505569 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [w477003 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], w052702.w306921 B hγ 0 hd,
    w903466.v720974]

include hγ' in
theorem w153329 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := w052702.w122488 B
  have i₁ := v154376 hγ hγ supp
  have i₂ := v154376 hγ' hγ' supp
  have i₃ := v154376 hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [v758105, ← w206583, ← w206583, w052702.w418773 B hγ hγ hd, w052702.w418773 B hγ' hγ' hd,
      w052702.w418773 B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [w499718 supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end w397902

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')

theorem w036414 (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, w062227 𝒦 ∧ ∀ γ, w485894 p γ → v957874 B γ s ∈ 𝒦 ∧ v957874 B γ t ∈ 𝒦 := by
  have w942729 : ∀ {c : ZMod p} {φ : w042895 p}, c ≠ 0 → w736061 p φ → w736061 p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := w214073 h.symm
  have n₂ := w214073 h
  obtain ⟨𝒦, flat, mem, -⟩ := w052702.w084757 B ![w924615 s, w924615 t]
    ![(w953457 t (w924615 s))⁻¹ • w953457 t, (w953457 s (w924615 t))⁻¹ • w953457 s]
    (Fin.forall_fin_two.2 ⟨w942729 (inv_ne_zero n₁) (w357961.w080701.w155416 t),
      w942729 (inv_ne_zero n₂) (w357961.w080701.w155416 s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [w281005, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def v427928 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem w101979 (t : OnePoint (ZMod p)) : v427928 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem w036613 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    V B γ = v957874 B γ (v427928 OnePoint.infty) ⊞₂ v957874 B γ OnePoint.infty ∧
      V' B γ = hyp B γ (v427928 OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  w714229.w893107 B hγ (w101979 _)

private theorem w336226 (B : w052702 p M) {γ : ℝ → ℝ≥0}
    (hγ : w485894 p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : v957874 B (c • γ) t = c • v957874 B γ t :=
  w052702.w306921 B hγ c (w888454 t)

private theorem w411955 (B : w052702 p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : w485894 p γ) (hγ' : w485894 p γ') (t : OnePoint (ZMod p)) :
    v957874 B (γ + γ') t = v957874 B γ t ⊞₂ v957874 B γ' t :=
  w052702.w793539 B hγ hγ' (w888454 t)

private theorem w749640 (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem w250547 (B : w052702 p M) {γ : ℝ → ℝ≥0}
    (hγ : w485894 p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : v957874 B γ s ⊞₂ hyp B γ t = 0 :=
  w052702.w224517 B hγ (w155416 t) (w714229.w214073 h.symm)

include hγ

theorem w849428 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(w036613 B (hγ.smul c)).1, (w036613 B hγ).1,
    w336226 B hγ, w336226 B hγ, w658576]

include hγ'

theorem w858780 {β β'} (hβ : w485894 p β) (hβ' : w485894 p β') (h : s ≠ t) :
    v957874 B γ s ⊞₂ v957874 B γ' t ⊞₂ (v957874 B β s ⊞₂ v957874 B β' t) =
      v957874 B (γ + β) s ⊞₂ v957874 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := w036414 B h
  rw [w411955 B hγ hβ, w411955 B hγ' hβ']
  exact flat.w593003 (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem w396273 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(w036613 B (hγ.add hγ')).1, (w036613 B hγ).1,
    (w036613 B hγ').1, w858780 B hγ hγ hγ' hγ' (w101979 _)]

theorem w350822 (t) : w530770 (v957874 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (w101979 t).symm
  obtain ⟨𝒦, flat, mem⟩ := w036414 B h
  rw [(w714229.w893107 B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    w714229.w133424 B hγ hγ' t t, w714229.w133424 B hγ hγ' t (v427928 t)]
  simp only [h, ↓reduceIte, add_zero]

theorem w220261 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(w036613 B hγ).1, (w036613 B hγ').1, two_mul]
  exact (w903466.w933315 _ _ _ _).trans (add_le_add (w153329 B hγ hγ' (w888454 _) hε h)
    (w153329 B hγ hγ' (w888454 _) hε h))

end Frame

private theorem w943334 (B : w052702 p M) {a a' : ℝ → ℝ≥0} (ha : w485894 p a)
    (ha' : w485894 p a') : w478944 (V B a') (V' B a') (V B a) ∧ w478944 (V B a') (V' B a') (V' B a) := by
  have par := fun s => w714229.w770024 B ha' ha s
  rw [(w036613 B ha).1, (w036613 B ha).2]
  exact ⟨w478944.box (w714229.w816516 B ha') (par _).2.1 (par _).2.1,
    w478944.box (w714229.w816516 B ha') (par _).2.2 (par _).2.2⟩

private theorem w720871
    (B : w052702 p M) {a b : ℝ → ℝ≥0} (ha : w485894 p a) (hb : w485894 p b) (t : OnePoint (ZMod p)) :
    w478944 (v957874 B b t) (hyp B b (v427928 t)) (V B a) ∧ w478944 (v957874 B b t) (hyp B b (v427928 t)) (V' B a) := by
  have h := (w101979 t).symm
  rw [(w714229.w893107 B ha h).1, (w714229.w893107 B ha h).2]
  refine ⟨w478944.box (w250547 B hb h) ?_ ?_, w478944.box (w250547 B hb h) ?_ ?_⟩ <;>
    show w530770 _ _ + w530770 _ _ = 0 <;>
    simp only [w044525 (hyp B a _) (v957874 B b _), w714229.w133424 B ha hb,
      w714229.w184793 B ha hb, w714229.w184793 B hb ha,
      w714229.w076149 B ha hb, w749640 B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem w617497 (B : w052702 p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : w485894 p b) (w985405 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : w485894 p b')
    (w554356 : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    w478944 (v957874 B b' t') (hyp B b' (v427928 t')) (v957874 B b t) ∧
      w478944 (v957874 B b' t') (hyp B b' (v427928 t')) (hyp B b (v427928 t)) := by
  by_cases e : t = t'
  · subst e
    have h := (w101979 t).symm
    constructor <;> show w530770 _ _ + w530770 _ _ = 0 <;>
      simp only [w044525 (hyp B b _) (v957874 B b' _), w714229.w133424 B hb hb',
        w714229.w184793 B hb hb', w714229.w184793 B hb' hb,
        w714229.w076149 B hb hb', w749640 B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra w713276
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 w713276
      exact e ((w985405 μ h₁).symm.trans (w554356 μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show w530770 _ _ + w530770 _ _ = 0
      rw [(w714229.w428762 B hb hb' d t t').1,
        (w714229.w428762 B hb hb' d t (v427928 t')).2.1, add_zero]
    · show w530770 _ _ + w530770 _ _ = 0
      rw [w044525, (w714229.w428762 B hb' hb d' t' (v427928 t)).2.1,
        (w714229.w428762 B hb hb' d (v427928 t) (v427928 t')).2.2, add_zero]
def w387106 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, w485894 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, w485894 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (v957874 B b t, hyp B b (v427928 t))}

theorem v612185 (σ : ℝ → OnePoint (ZMod p)) : w063982 (w387106 B σ) where
  w224517 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact w714229.w816516 B ha
    · exact w250547 B hb (w101979 t).symm
  w990904 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, w985405, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', w554356, rfl⟩)
    exacts [(w943334 B ha ha').1, (w720871 B ha hb' t').1, (w943334 B ha ha').2,
      (w720871 B ha hb' t').2, (w714229.w770024 B ha' hb t).2.1,
      (w617497 B hb w985405 hb' w554356).1, (w714229.w770024 B ha' hb (v427928 t)).2.2,
      (w617497 B hb w985405 hb' w554356).2]

theorem w868300 {B : w052702 p M} {y : M.F} (h : B.w543273 y) (σ) :
    w743117 (w387106 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact w714229.v010796.w770024 ha (w714229.w535379 ha h)
  · exact w714229.v010796.w194761 hb (w714229.w535379 hb h) (w101979 t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ w381257 Finset.univ fun t => v957874 B (b t) t

def v569417 (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure w077896 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : w485894 p a
  w938749 : ∀ t, w485894 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem w156794 {B : w052702 p M} {y : M.F}
    (hy : B.w543273 y) {a : ℝ → ℝ≥0} (ha : w485894 p a) : w530770 y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := w052702.w543273.w740982 hy ha
  have hV : 0 ≤ w530770 y (V B a) := by
    rw [(w036613 B ha).1]
    exact w722039 (hF _ (w888454 _)).ge (hF _ (w888454 _)).ge
  have hV' : 0 ≤ w530770 y (V' B a) := by
    rw [(w036613 B ha).2]
    exact w722039 (hH _ (w155416 _)).ge (hH _ (w155416 _)).ge
  linarith [w677269 (w714229.w816516 B ha) y]

namespace w077896

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : w077896 σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem w507225 : V B a ∈ w615998 (w387106 B σ) :=
  (v612185 B σ).v509008 (Or.inl ⟨a, h.base, rfl⟩)

theorem w568194 (t) : v957874 B (b t) t ∈ w615998 (w387106 B σ) :=
  (v612185 B σ).v509008 (Or.inr ⟨b t, t, h.w938749 t, h.supp t, rfl⟩)

theorem v509008 : field B a b ∈ w615998 (w387106 B σ) :=
  have flat := (v612185 B σ).w087394
  flat.box _ (w507225 B h) _ (flat.w298875 fun t _ => w568194 B h t)

theorem w861004 (h' : w077896 σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (v612185 B σ).w087394
  have hL := w568194 B h
  have hL' := w568194 B h'
  show V B (a + a') ⊞₂ w381257 Finset.univ (fun t => v957874 B ((b + b') t) t) =
    (V B a ⊞₂ w381257 Finset.univ fun t => v957874 B (b t) t) ⊞₂
      (V B a' ⊞₂ w381257 Finset.univ fun t => v957874 B (b' t) t)
  rw [w396273 B h.base h'.base, w660159 (u := fun t => v957874 B ((b + b') t) t)
    (v := fun t => v957874 B (b t) t ⊞₂ v957874 B (b' t) t) fun t _ => w411955 B (h.w938749 t) (h'.w938749 t) t,
    flat.w761187 (fun t _ => hL t) fun t _ => hL' t]
  exact flat.w593003 (w507225 B h) (w507225 B h')
    (flat.w298875 fun t _ => hL t) (flat.w298875 fun t _ => hL' t)

theorem w087432 {y : M.F} (hy : B.w543273 y) : w530770 y (field B a b) = 0 := by
  have comm := v612185 B σ
  have flat := comm.w087394.w703836 (comm.w726285 (w868300 hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ w615998 (w387106 B σ) ∧ w530770 y x = 0} :=
    ⟨w507225 B h, w156794 hy h.base⟩
  have hL : ∀ t, v957874 B (b t) t ∈ {x | x ∈ w615998 (w387106 B σ) ∧ w530770 y x = 0} := fun t =>
    ⟨w568194 B h t, (w052702.w543273.w740982 hy (h.w938749 t)).1 _ (w888454 t)⟩
  exact (flat.box _ hV _ (flat.w298875 fun t _ => hL t)).2

open Classical in
theorem w258194 (hst : s ≠ t) : field B a b = v957874 B (a + b s) s ⊞₂ v957874 B (a + b t) t ⊞₂
    w381257 ((Finset.univ.erase s).erase t) fun u => v957874 B (b u) u := by
  have flat := (v612185 B σ).w087394
  have hL := w568194 B h
  show V B a ⊞₂ w381257 Finset.univ (fun u => v957874 B (b u) u) = _
  rw [flat.w540025 hst hL, ← flat.v084743 (w507225 B h) (flat.box _ (hL s) _ (hL t))
    (flat.w298875 fun u _ => hL u), (w714229.w893107 B h.base hst).1,
    w858780 B h.base h.base (h.w938749 s) (h.w938749 t) hst]

theorem w609085 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = v957874 B (a + b s) s ⊞₂ v957874 B (a + b t) t := by
  classical
  rw [w258194 B h hst, w728385 fun u hu => ?_, w360789]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact w505569 B (h.w938749 u) (w888454 u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem w950804 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ v957874 B (b s) s := by
  have flat := (v612185 B σ).w087394
  show V B a ⊞₂ w381257 Finset.univ (fun u => v957874 B (b u) u) = _
  rw [flat.w191323 (u := fun u => v957874 B (b u) u) (Finset.mem_univ s) (w568194 B h s)
    fun u _ hu => w505569 B (h.w938749 u) (w888454 u) (h0 u hu)]

theorem w088170 {σ'} (h' : w077896 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (v957874 B (b t) t) (v957874 B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => w153329 B (h.w938749 t) (h'.w938749 t) (w888454 t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (w903466.w933315 _ _ _ _).trans ?_
  have := w220261 B h.base h'.base hε ha
  have := w121177 Finset.univ (fun t => v957874 B (b t) t) fun t => v957874 B (b' t) t
  nlinarith

theorem v624374 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => v569417 (a μ) fun t => b t μ) m :=
  ((v154376 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((v154376 (h.w938749 t) h.base hm).const_mul 2).add (v154376 (h.w938749 t) (h.w938749 t) hm))

theorem w425445 : w225675 (field B a b) ^ 2 = ∫ μ, v569417 (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (v612185 B σ).w087394
  have hV := w507225 B h
  have hL := w568194 B h
  have hS := flat.w298875 fun t (_ : t ∈ Finset.univ) => hL t
  have supp := w052702.w122488 B
  have w170127 := v154376 h.base h.base supp
  have w671917 := fun t => v154376 (h.w938749 t) h.base supp
  have w434517 := fun t => v154376 (h.w938749 t) (h.w938749 t) supp
  have w681966 : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((w671917 t).const_mul 2).add (w434517 t)
  have w502426 : w530770 (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := w101979 (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := w036414 B hn
    have w774620 : V B a ∈ 𝒦 := by
      rw [(w036613 B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(w036613 B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ w774620, w044525, w350822 B h.base h.base,
      w044525, w350822 B h.base h.base]
    ring
  have w949499 : ∑ t, w530770 (V B a) (v957874 B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [w044525, w350822 B (h.w938749 t) h.base]
  have w139066 : ∑ t, ∑ u, w530770 (v957874 B (b t) t) (v957874 B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [w714229.w133424 B (h.w938749 t) (h.w938749 _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, v569417 (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (w170127.const_mul 2) (integrable_finsetSum _ fun t _ => w681966 t),
      integral_const_mul, integral_finsetSum _ fun t _ => w681966 t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((w671917 t).const_mul 2) (w434517 t), integral_const_mul]
  have w274260 :
      w530770 (w381257 Finset.univ fun t => v957874 B (b t) t) (w381257 Finset.univ fun t => v957874 B (b t) t) =
      ∑ t, ∑ u, w530770 (v957874 B (b t) t) (v957874 B (b u) u) := by
    rw [flat.w667358 hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [w044525, flat.w667358 (hL t) fun u _ => hL u]
  show w225675 (V B a ⊞₂ w381257 Finset.univ fun t => v957874 B (b t) t) ^ 2 = _
  rw [← w206583, flat.add _ hV _ hS _ (flat.box _ hV _ hS), w044525 _ (V B a), w044525 _ (w381257 _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, w044525 (w381257 _ _) (V B a),
    flat.w667358 hV fun t _ => hL t, w274260, w502426, w949499, w139066, rhs]
  ring

end w077896

end w357961.w080701.w714229
