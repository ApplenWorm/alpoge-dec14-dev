module
public import P.M09036
public import P.M30483
public import P.M19182
public import P.M72478
public import P.M44901
public import P.M42796
public import P.M88789
public import P.M74471
public import P.M51594

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w621322 (w : w178017 L) (sc : w816080) (g : w566519) (w501155 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → v088177 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324) (p : v921748 L) (s : σ → ℝ) (cS : ℕ) where
  sc' : w816080
  w454187 : w816080
  w800205 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  w812146 : w.w451918 cS sc' g
  w491744 : w454187.ω = sc.ω ∧ w454187.n = sc.n ∧ w454187.lo = sc.lo ∧ w454187.Y = sc.Y ∧ w454187.T = 2 * sc.T
  e'' : w454187.e = (sc.T ^ 30)⁻¹
  τ'' : w454187.τ ≤ sc.τ ∧ w454187.τ ≤ sc'.τ ∧ w454187.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ w454187.G ∧ sc'.G ≤ w454187.G
  h : ℕ
  D : σ → ℕ
  w166199 : σ → ℕ
  w823104 : NeZero h
  w016589 : ∀ α, NeZero (D α)
  w492918 : ∀ α, NeZero (w166199 α)
  w804506 : ∀ α, NeZero (D α * h ^ 2)
  w712866 : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  w961481 : ∀ α, (w166199 α : ℝ) * sc.T ^ 41 ≤ q α
  w887420 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  w261954 : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  w337124 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  w766968 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  w291628 : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ w166199 α
  w161847 : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * w166199 α
  w496594 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (w166199 α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  w839895 : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  w173335 : ∀ α, @w178017.w514595 L _ _ _ w w454187 w501155 (w166199 α) (w492918 α)
    (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  w121925 : ∀ α, @w178017.w514595 L _ _ _ w w454187 w501155 (D α * h ^ 2) (w804506 α)
    (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  w973593 : ∀ (U' : ∀ α, w131897 → w778835 w.D (w166199 α)) (Y' : ∀ α, w131897 → w778835 w.D (D α * h ^ 2)),
    (∀ α, @w369767 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (w492918 α)) (U' α)) →
    (∀ α, @w369767 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (w804506 α)) (Y' α)) →
    w.w937997 sc' (w408918 w501155 fun k : σ ⊕ σ => k.elim
        (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.w623945 1 (U' α)) (fun α => w.w623945 1 (Y' α)))
      (w381257 Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (w173335 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (w121925 α).Y (Y' α)))
  w196975 : ∀ α, w.w514595 w454187 w501155 (q α) (S α).w321324
  w524077 : ∀ α, (w196975 α).Y = (J α).Y

attribute [instance] w621322.w823104 w621322.w016589 w621322.w492918 w621322.w804506

abbrev w621322.w673210 {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324} {p : v921748 L} {s : σ → ℝ} {cS : ℕ}
    (ST : w621322 w sc g w501155 S hi q J p s cS) : Type :=
  (∀ α : σ, w778835 w.D (ST.w166199 α)) × (∀ _ : σ, w778835 w.D (ST.h ^ 2)) × (∀ _ : σ, w778835 w.D ST.h) ×
    (∀ α : σ, w778835 w.D (ST.D α))

open w481519 w530294

theorem w953570 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g → ∀ (w501155 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324) (p : v921748 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (w621322 w sc g w501155 S hi q J p s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4, ?_⟩
  intro w sc g w080981 w501155 σ _ _ hcard S w430589 hi w773264 q _ hq w142431 J p _hP s hs
  obtain ⟨⟨⟨he, w665466⟩, hW⟩, w144036⟩ := id w080981
  have w875379 : w.w183439 sc.ω ⌊sc.lo⌋₊ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4))⁻¹ := w144036.2.1
  have w881279 : w.w809109 ^ 10 ≤ sc.T := w144036.2.2
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have w390048 : w386538 (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) sc g sc.T := w883580.w481519.w451129 hW (by omega)
  have w785563 : w386538 (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) sc g sc.T := w883580.w481519.w451129 hW (by omega)
  have w453616 : ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    w014446 (ch := ch + 2) hT hβ w390048.2.2.2.2.1
  have w681963 : sc.e ≤ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have w099661 : (max sc.G ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    w237586 (ch := ch + 2) hT hβ w390048.2.2.2.2.1 sc.w659948 sc.w126749 w681963 (by linarith [sc.w935568])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.w751549 (by linarith)).le.trans h.1
  have w168988 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (w778384 hT) g.w751549.le)
  have w380926 : w.w819806 ch sc g sc.T := w178017.w819806.w635123 w w144036 h1 (by omega)
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
  have w579870 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w628739 : 0 ≤ w.w809109 := by linarith
  have w798550 : w.w809109 ≤ sc.T := by
    rcases le_total w.w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num : (10 : ℕ) ≠ 0)).trans w881279
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans w798550
  have w515559 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (w463485 hW (by omega)))
  have w275508 : 1 ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := one_le_mul_of_one_le_of_one_le w110546 w515559
  have w618193 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ h1
  have w423175 : ∀ α, (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) ≤ q α := fun α => by
    have w600512 : (Fintype.card w.D : ℝ) ≤ g.β * sc.T := w958299.trans (le_mul_of_one_le_left (by linarith) hβ)
    calc (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3)
        = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (Fintype.card w.D : ℝ) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (g.β * sc.T) :=
        mul_le_mul_of_nonneg_left w600512 (by positivity)
      _ = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4) := by ring
      _ ≤ q α := hq α
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have w502370 : ∀ α, Real.log (q α) ≤ sc.T := fun α =>
    (le_mul_of_one_le_left (Real.log_nonneg (w094685 α)) w110546).trans (w142431 α)
  obtain ⟨h, w420040, w004599⟩ : ∃ h : ℕ, sc.T ^ 41 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 41 :=
    ⟨⌈sc.T ^ 41⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 41 by positivity)
      have := one_le_pow₀ (n := 41) h1
      linarith⟩
  have w240261 := fun α => w787808 (ch := ch + 2) (cS := cS) (P := sc.T ^ 3) hT w785563.2.2.1 w275508 (w423175 α)
    (w502370 α) le_rfl w665466 w420040 w004599
  choose w026565 w076694 w065424 using w240261
  have w938553 : ∀ α {x : ℝ}, 0 < x → x ≤ q α → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T := fun α x hx hxq =>
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxq) w579870).trans (w142431 α)
  have w416294 : ∀ α, (0 : ℝ) < w076694 α := fun α => by have := (w065424 α).2.1; exact_mod_cast this
  have w597482 : ∀ α, (0 : ℝ) < ((w026565 α * h ^ 2 : ℕ) : ℝ) := fun α => by
    have w860464 : (1 : ℝ) ≤ w026565 α := by exact_mod_cast (w065424 α).1
    have h2' : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h1) w420040)
    push_cast; nlinarith
  have w931515 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (w076694 α) + (Fintype.card w.D : ℝ) * Real.log ((w026565 α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    w889642 hT hcard _ _ (fun α => w938553 α (w416294 α) (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun α => w938553 α (w597482 α) (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have w823104 : NeZero h := ⟨by
    have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) w420040
    exact_mod_cast (show (h : ℝ) ≠ 0 by linarith)⟩
  have w016589 : ∀ α, NeZero (w026565 α) := fun α => ⟨by have := (w065424 α).1; omega⟩
  have w492918 : ∀ α, NeZero (w076694 α) := fun α => ⟨by have := (w065424 α).2.1; omega⟩
  have w804506 : ∀ α, NeZero (w026565 α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (w016589 α).out (pow_ne_zero _ w823104.out)⟩
  have hst : ∀ α (k : ℕ), w849085 sc.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      g.w616240 (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      ∀ m μ, w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≤ 1 :=
    fun α k => w389565 sc.n g p.1.P (S α) (hi α) (w430589 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≠ 0 →
      1 < μ ∧ μ < sc.lo := by
    have w108647 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ w108647.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => w203555 (hst α k).2.1 hβ hW.2.1 hlo
  have w004919 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (w076694 α : ℝ) := fun α =>
    (w470636 w110546 (by positivity) w618193).trans (w065424 α).2.2.2.2.2.2.2.2.2.1
  have w075690 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((w026565 α * h ^ 2 : ℕ) : ℝ) := fun α =>
    (w470636 w110546 (by positivity) w618193).trans (w065424 α).2.2.2.2.2.2.2.2.2.2.2.1
  have w686431 : ∀ α, w.w223076 sc.ω w501155 (w076694 α) sc.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w w501155 sc g w380926 _ (w076694 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (w004919 α)
      (w065424 α).2.2.2.2.2.2.2.2.2.2.1).some
  have w222778 : ∀ α, w.w223076 sc.ω w501155 (w026565 α * h ^ 2) sc.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w w501155 sc g w380926 _ (w026565 α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2 (w075690 α)
      (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set w396678 := w921223 sc g cS (ch + 2) hβ w453616 with w815473
  set w892879 := w761765 sc g cS (ch + 2) hβ w099661 with w353900
  have w688451 : sc.T ^ ch ≤ w892879.G ∧ g.β * sc.T ^ ch ≤ w892879.G := by
    have w108647 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans w108647
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) w108647 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) w108647 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have w441559 : (sc.T ^ (3 * cS + 30))⁻¹ ≤ w892879.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : w892879.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have w660186 : w.w231743 w892879.ω := w875379.2.1
  have w944431 : sc.T ≤ w892879.T := by show sc.T ≤ 2 * sc.T; linarith
  have w112085 : ∀ α, ∃ w173335 : w.w514595 w892879 w501155 (w076694 α) (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0), w173335.Y = (w686431 α).Y :=
    fun α => w508630 w w892879 (w686431 α) w688451.1 w688451.2 w441559 hτ2 w441559 w660186 (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (by rw [mul_assoc]; exact (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((w938553 α (w416294 α) (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans w944431)
  have w380577 : ∀ α, ∃ w121925 : w.w514595 w892879 w501155 (w026565 α * h ^ 2) (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1), w121925.Y = (w222778 α).Y :=
    fun α => w508630 w w892879 (w222778 α) w688451.1 w688451.2 w441559 hτ2 w441559 w660186 (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (by rw [mul_assoc]; exact (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((w938553 α (w597482 α) (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans w944431)
  have w639965 : ∀ α, ∃ J' : w.w514595 w892879 w501155 (q α) (S α).w321324, J'.Y = (J α).Y := fun α =>
    (J α).v746314 w rfl rfl rfl rfl w944431
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (by rw [mul_assoc]; exact (w065424 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  choose w173335 w175590 using w112085
  choose w121925 w136104 using w380577
  choose w196975 w620395 using w639965
  refine ⟨{
    sc' := w396678
    w454187 := w892879
    w800205 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    w812146 := ?_
    w491744 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := w026565
    w166199 := w076694
    w823104 := w823104
    w016589 := w016589
    w492918 := w492918
    w804506 := w804506
    w712866 := w420040
    h_le := w004599
    w961481 := fun α => (w065424 α).2.2.1
    w887420 := fun α => (w065424 α).2.2.2.1
    w261954 := fun α => (w065424 α).2.2.2.2.1
    w337124 := fun α => w530762 hW (by omega) (hq α)
    w766968 := fun α => by
      have := (w065424 α).2.2.2.2.2.1
      rw [mul_assoc] at this
      show sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ _
      exact (le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith)
        (by positivity)) _)) w110546).trans this
    w291628 := fun α => (w065424 α).2.2.2.2.2.2.1
    w161847 := fun α => (w065424 α).2.2.2.2.2.2.2.1
    w496594 := w931515
    w839895 := fun α => by rw [mul_assoc]; exact (w065424 α).2.2.2.2.2.2.2.2.1
    w173335 := w173335
    w121925 := w121925
    w973593 := ?_
    w196975 := w196975
    w524077 := w620395 }⟩
  · refine ⟨⟨⟨?_, ?_⟩, w991973 hW (by omega)⟩, w991973 hW (by omega), ?_, w881279.trans (w778384 hT)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
    · show w.w183439 sc.ω ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ cS)⁻¹
      refine w178017.w183439.mono w ?_ w875379
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim w076694 (fun α => w026565 α * h ^ 2)
    let w141433 : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
      (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) w492918 w804506 k
    let w031389 : ∀ k, w.w223076 w396678.ω w501155 (qq k) w396678.n (w141433 k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.w223076 w396678.ω w501155 (qq k) w396678.n (w141433 k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) w686431 w222778 k
    let w018871 : ∀ k, w131897 → w778835 w.D (qq k) := fun k => Sum.rec (motive := fun k => w131897 → w778835 w.D (qq k)) U' Y' k
    have w492985 : ∀ k, w369767 (w018871 k) := fun k => Sum.rec (motive := fun k => w369767 (w018871 k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have w106705 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one w106705).2 (w168988 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have w665134 := w507389 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ w390048.2.2.2.2.1 (by omega)
      (by push_cast; linarith) w579870 w958299 w628739 w798550
    have key := w178017.w490393 w w396678 (β := w501155) w031389
      (fun k => Sum.rec (motive := fun k => w849085 sc.n (w141433 k)) (fun α => (hst α 0).1) (fun α => (hst α 1).1) k)
      w018871 w492985 cc hcc hN (by omega) (one_le_pow₀ (by linarith)) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) w660186 w665134.1 le_rfl w665134.2.1 w665134.2.2.1 w665134.2.2.2.1 w665134.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * w396678.T) 0)
        (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * w396678.T) 1)) =
        (fun k m μ => cc k * w141433 k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (w794048 g _ _ _ (hs0 α) w106705 0 m μ).symm
      | inr α => exact (w794048 g _ _ _ (hs0 α) w106705 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => w.w623945 1 (U' α)) (fun α => w.w623945 1 (Y' α))) =
        (fun k => w.w623945 1 (w018871 k)) := by
      funext k; cases k <;> rfl
    have w694113 : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * w396678.T)).toNNReal • (w173335 α).Y (U' α))
        (fun α => (s α / (g.β * w396678.T)).toNNReal • (w121925 α).Y (Y' α))) = (fun k => cc k • (w031389 k).Y (w018871 k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (w173335 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (w686431 α).Y (U' α)
        rw [w175590]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (w121925 α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (w222778 α).Y (Y' α)
        rw [w136104]
    rw [e1, e2, w694113]
    exact key

end w883580.Field.v690086
