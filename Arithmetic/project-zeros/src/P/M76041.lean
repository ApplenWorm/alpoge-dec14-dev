module
public import P.M30832
public import P.M05139

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace w357961.w560388.w901268
open w080701
variable {p m d : ℕ}

theorem w566990 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : w234091 p m) (j : Fin d → ℕ) (l : Fin d) : w617383 p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • v099498 g l
theorem w809505 (g : w234091 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ v930599 g j :=
  le_iSup (fun l : Fin d => v642264 (v099498 g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem w523857 {g : w234091 p m} {j : Fin d → ℕ} {N : w943200 p m} : v930599 g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [v930599, v642264, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem w261879 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem w707265 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : w234091 p m, w666990.w231743 h d ∧ ∀ l : Fin d, v099498 h l = v663444 l - c l • v663444 l₀ := by
  classical
  let ψ : Module.Dual _ (w617383 p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have w278090 : ∀ l : ℕ, d ≤ l → ψ (v663444 l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have w305471 : ∀ l : Fin d, ψ (v663444 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨w703576.w269636 ψ (v663444 l₀) (by rw [w305471, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, w278090⟩), w703576.w250638 _ _ w278090
    (w703576.w164886 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [v099498, w703576.w539349, w305471, neg_smul, ← sub_eq_add_neg]
theorem w596705 (g : w234091 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : w234091 p m, w666990.w231743 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, w660186, hh⟩ := w707265 l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, w660186, fun l => ?_⟩
  change _ • g.1 (v099498 h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem w801137 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : w943200 p m} {v : w617383 p m}
omit [Fact p.Prime]

theorem w168708 (w511153 : N₁ ⋖ N) (w573381 : v ∈ N) (hv₁ : v ∉ N₁) {x : w617383 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (w511153.wcovBy.eq_or_eq le_sup_left
      (sup_le w511153.le ((Submodule.span_singleton_le_iff_mem _ _).2 w573381))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem w465401 (w511153 : N₁ ⋖ N) (w573381 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := w168708 w511153 (N.smul_mem _ w573381) h w573381
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, w261879, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem w933655 {g : w234091 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : w943200 p m}
    (w511153 : N₁ ⋖ v930599 g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = v930599 g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, w261879, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : v930599 g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := w523857.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [w465401 w511153 (w809505 g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : v930599 g j ≤ v930599 g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    w523857.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using w809505 g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (w511153.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases w801137 c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using w809505 g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem w005695 {g : w234091 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : w943200 p m}
    (w511153 : N₁ ⋖ v930599 g j) :
    ∃ (h : w234091 p m) (l₀ : Fin d), w666990.w231743 h d ∧ 0 < j l₀ ∧ v930599 g j = v930599 (g * h) j ∧
      N₁ = v930599 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (w511153.lt.trans_le (w523857.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, w159613⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ w159613
  choose c hc using fun l => w168708 w511153 (w809505 g j l₀) hl₀ (w809505 g j l)
  obtain ⟨h, w660186, hh⟩ := w596705 g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (w159613 l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : v930599 g j = v930599 (g * h) j := by
    refine le_antisymm (w523857.2 fun l => ?_) (w523857.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (w809505 _ _ _) (Submodule.smul_mem _ _ (w809505 _ _ _))
    · rw [hh]
      exact sub_mem (w809505 _ _ _) (Submodule.smul_mem _ _ (w809505 _ _ _))
  obtain ⟨pos, hN⟩ := w933655 hj (heq ▸ w511153) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, w660186, pos, heq, hN⟩

end w357961.w560388.w901268
