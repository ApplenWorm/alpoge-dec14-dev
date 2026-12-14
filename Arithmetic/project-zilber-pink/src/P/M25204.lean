module
public import P.M25131
public import P.M95757
public import P.M65838
public import P.M07097
public import P.M34102

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189
open w357961 w903466 v767560

namespace w990591

theorem w436961 {M : Type*} [w694147 M] {x z : w560912 M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.v804745 R) (w925840 : z.v804745 R) :
    ∫ a, w919496.v560712 (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), w919496.v560712 (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => w919496.v560712 (x.step a) (z.step a) with hf
  have hint : Integrable f := w371586.w543354 x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have w107972 : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, w925840.low a h1, w919496.w445792]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, w925840.high a h2, w919496.w445792]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have w009678 : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => w107972 j

end w990591

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w832247 {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (q : v921748 L)
    (E' : w904492.v999155 (h.A.res q.1.P).M k) (hE : E.w540751 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.w420401 q (E.v565840.v892529 ((p.1 : L), (p.2 : L)))) (E'.v565840.v892529 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462),
        w919496.v560712 ((h.res q).red ((E.v565840.v892529 ((p.1 : L), (p.2 : L))).step (E.w492462 - j)))
          ((E'.v565840.v892529 (q.1.ι p.1, q.1.ι p.2)).step (E.w492462 - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.v565840.v892529 ((p.1 : L), (p.2 : L)) with hy
  set z := E'.v565840.v892529 (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have w181890 : E'.w492462 = E.w492462 := by
    simp only [w904492.v999155.w492462, hE.2.2]
  have hyI : w904492.w327685 y E.w492462 := w904492.v999155.w093978 E.tov999155 hp0
  have hzI : w904492.w327685 z E.w492462 := by
    rw [← w181890]
    exact w904492.v999155.w093978 E' hq
  have hxs : ∀ a, (h.w420401 q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [v166225.w420401, Field.w507421.w420401, w560912.w040377]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (w919496.w015167 ?_).symm
    rw [w919496.w217093 bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).w884336 (⊥ : h.W.M.Sub Unit)
    rw [← w322504.w230914, ← w322504.w230914] at e
    rw [e]
    simp only [w322504.w230914, w322504.w629957]
  have w072924 := hyI.w694196
  have w925840 := hzI.w694196
  have hxW : (h.w420401 q y).v804745 E.w492462 :=
    ⟨fun a ha => by rw [hxs, w072924.low a ha, (h.res q).w771813],
      fun a ha => by rw [hxs, w072924.high a ha, hbot]⟩
  have hx' : ∀ a, (h.w420401 q y).step a = (h.w420401 q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := w560912.w542077 hxW w925840
  rw [← w371586.w193915, w990591.w436961 hx' hzI.1 hxW w925840] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.w492462),
      w919496.v560712 ((h.res q).red (y.step (E.w492462 - j))) (z.step (E.w492462 - j)) :=
    Finset.sum_nonneg fun j _ => w919496.w678893 _ _
  have w221876 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end w883580.Field.w696189
