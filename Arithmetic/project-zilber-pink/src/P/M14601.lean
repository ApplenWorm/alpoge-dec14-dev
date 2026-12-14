module
public import P.M71284
import P.M30674
import P.M84161

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

private theorem w823713 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : w131897) : 0 ≤ w136914 (v724479 q l) o ∧ w136914 (v724479 q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [w136914]; positivity, ?_⟩
  simp only [w136914]
  exact_mod_cast ZMod.val_lt _

private theorem w120072 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : w131897) :
    0 ≤ w258373 H N' o ∧ w258373 H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := w823713 hH 0 o
  obtain ⟨h3, h4⟩ := w823713 hN 1 o
  simp only [w258373]
  constructor <;> nlinarith

theorem w800425 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : w131897 → ZMod (H * N'), w369767 X ∧ w136914 X = w258373 H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : w369767 (v908891 (v724479 H 0) (v724479 N' 1)) :=
    w250976.2 ⟨v724198.w333730 hH 0, v724198.w333730 hN 1, v724198.w545128 (by intro h; have h2 := congrArg Prod.snd h; simp [v558972] at h2)⟩
  have hf : w704569 (w258373 H N') (v908891 (v724479 H 0) (v724479 N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [w258373, w136914, h.1, h.2]
  have w107972 : ∀ o, ((w258373 H N' o : ZMod (H * N')).val : ℤ) = w258373 H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := w120072 hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (w258373 H N' o : ZMod (H * N')), ⟨(hU.1.w966344 hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : v780494 (fun o => (w258373 H N' o : ZMod (H * N')) = c) =
        v780494 (fun o => ((v724479 H 0 o).val : ℤ) + (H : ℤ) * ((v724479 N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine w063112.w262259 fun o => ?_
      constructor
      · intro h
        have := w107972 o
        rw [h] at this
        simp only [w258373, w136914] at this
        omega
      · intro h
        have h' : w258373 H N' o = (c.val : ℤ) := by simp only [w258373, w136914]; omega
        rw [h']
        simp
    rw [e1, v724198.w513994 (Z := fun _ => ()) hU (v724198.w873154 hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, v780494 (fun _ : w131897 => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact w063112.w147101 fun _ => h
      · exact w063112.w030168 fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact w107972 o

theorem w610700 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : w328301, w205776 g (w258373 H N') = (fun o => w258373 H N' o + (H : ℤ) * w752671 N' o) ∧
      w205776 g (w752671 N') = fun o => -w752671 N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, w066047 τ (w066047 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({v558972 N' 1, v558972 N' 2} : Finset v642603), w066047 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [w066047, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : w328301 := ⟨w266480 τ, ⟨_, w063112.w192030 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : w131897), w205776 g (v724479 q l) o = ((o (w066047 τ (v558972 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [w205776, Function.comp, v724479, g]
    rw [w063112.w807743]
  have e1 : w066047 τ (v558972 N' 1) = v558972 N' 2 := by
    (simp only [w066047, v558972, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : w066047 τ (v558972 N' 2) = v558972 N' 1 := by
    (simp only [w066047, v558972, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : w066047 τ (v558972 H 0) = v558972 H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [w066047, v558972, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [w066047, v558972, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, w136914 (v724479 N' 1) (g.1.symm o) = w136914 (v724479 N' 2) o := by
    intro o
    show ((v724479 N' 1 (g.1.symm o)).val : ℤ) = ((v724479 N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show v724479 N' 1 (g.1.symm o) = w205776 g (v724479 N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, w136914 (v724479 N' 2) (g.1.symm o) = w136914 (v724479 N' 1) o := by
    intro o
    show ((v724479 N' 2 (g.1.symm o)).val : ℤ) = ((v724479 N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show v724479 N' 2 (g.1.symm o) = w205776 g (v724479 N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, w136914 (v724479 H 0) (g.1.symm o) = w136914 (v724479 H 0) o := by
    intro o
    show ((v724479 H 0 (g.1.symm o)).val : ℤ) = ((v724479 H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show v724479 H 0 (g.1.symm o) = w205776 g (v724479 H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [w205776, Function.comp, w258373, w752671]
    rw [h0, h1]
    ring
  · funext o
    simp only [w205776, Function.comp, w752671]
    rw [h1, h2]
    ring

theorem w345683 {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : w131897 → ZMod m, w369767 (v908891 E₁ E₂) ∧ Indep E₂ (v908891 (w258373 H N') E₁) ∧
      v780494 (fun o => E₁ o ≠ w398963 m (w258373 H N') o) ≤ 2 * m / N' ∧
      v780494 (fun o => E₂ o ≠ w398963 m (w752671 N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have w595136 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) w595136]
    have h1 := mul_le_mul_of_nonneg_left w119855 (mul_nonneg hm0 w595136.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right w595136]
    linarith
  set W : w131897 → ZMod H × ZMod N' := v908891 (v724479 H 0) (v724479 N' 1) with w591657
  let w758954 : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : w258373 H N' = fun o => w758954 (W o) := rfl
  have hW : DependsOn W ((({v558972 H 0} ∪ {v558972 N' 1} : Finset v642603)) : Set v642603) :=
    w063112.w020749 (v724198.w542097 H 0) (v724198.w542097 N' 1)
  have w890631 : DependsOn (w258373 H N') ((({v558972 H 0} ∪ {v558972 N' 1} : Finset v642603)) : Set v642603) := by
    rw [hUW]
    exact w063112.w366782 hW (w063112.w733382 W w758954)
  set V : w131897 → ZMod m := w398963 m (w258373 H N') with w885043
  have w806293 : DependsOn V ((({v558972 H 0} ∪ {v558972 N' 1} : Finset v642603)) : Set v642603) :=
    w063112.w366782 w890631 (w063112.w733382 (w258373 H N') (fun z : ℤ => (z : ZMod m)))
  have w455506 : Loc V := ⟨_, w806293⟩
  obtain ⟨X, hX, w651203⟩ := w800425 hH hN (H := H) (N' := N')
  have w327966 : Indep X (fun _ => ()) := v724198.w873154 hX.1
  obtain ⟨E₀, w636585, w160181, w436371⟩ := v724198.w242266 (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX w327966
  have w107723 : v780494 (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (v724198.w262259 fun o => ?_)) (le_trans w436371 hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [w885043]
      simp only [w398963]
      rw [← w651203]
      simp only [w136914, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, w371426, -, w984145, w569729⟩ :=
    v724198.w445814 (Z := fun _ : w131897 => ()) w455506 w636585 w160181 ({v558972 N' 2} : Finset v642603)
  have hconst : DependsOn (fun _ : w131897 => ()) (((∅ : Finset v642603)) : Set v642603) := fun _ _ _ => rfl
  have w576414 : DependsOn E₁ (((∅ ∪ ({v558972 H 0} ∪ {v558972 N' 1}) ∪ U₁ : Finset v642603)) : Set v642603) :=
    w063112.w366782
      (w063112.w020749 (w063112.w020749 hconst w806293) (w063112.w866709 U₁))
      w569729
  have w806289 : DependsOn (v908891 (v908891 (w258373 H N') E₁) (v724479 N' 1))
      ((((({v558972 H 0} ∪ {v558972 N' 1}) ∪ (∅ ∪ ({v558972 H 0} ∪ {v558972 N' 1}) ∪ U₁)) ∪ {v558972 N' 1} : Finset v642603)) : Set v642603) :=
    w063112.w020749 (w063112.w020749 w890631 w576414) (v724198.w542097 N' 1)
  have w739633 : v558972 N' 2 ≠ v558972 H 0 := by
    intro h; have := congrArg Prod.snd h; simp [v558972] at this
  have h21 : v558972 N' 2 ≠ v558972 N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [v558972] at this
  have h2U : v558972 N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({v558972 N' 2} : Finset v642603)
      ((({v558972 H 0} ∪ {v558972 N' 1}) ∪ (∅ ∪ ({v558972 H 0} ∪ {v558972 N' 1}) ∪ U₁)) ∪ {v558972 N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨w739633, h21⟩, ⟨w739633, h21⟩, h2U⟩, h21⟩
  have hind : Indep (v724479 N' 2) (v908891 (v908891 (w258373 H N') E₁) (v724479 N' 1)) :=
    w188743 (v724198.w542097 N' 2) w806289 hdis
  obtain ⟨E', w745764, w515480, w821947⟩ := v724198.w242266 (m := m) hmN (v724198.w333730 hN 2) hind
  obtain ⟨w308939, w008264⟩ := Indep.w381272 w745764 w515480 (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, w250976.2 ⟨w371426, w308939, (v724198.w667195 w008264 (w063112.w918754 _ _)).symm.mono
    (w063112.w240671 _ _) (w063112.w656511 _)⟩,
    v724198.w667195 w008264 (w063112.w918754 _ _), le_trans w984145 w107723, ?_⟩
  refine le_trans (v724198.w344807 fun o h => ?_) (le_trans w821947 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, w398963, w752671, w136914, h']
  push_cast
  rfl

end w883580
