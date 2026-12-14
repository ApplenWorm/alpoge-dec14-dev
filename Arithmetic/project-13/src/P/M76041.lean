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

theorem w566990 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : w234091 p m) (j : Fin d → ℕ) (l : Fin d) : w617383 p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • v099498 g l

theorem w809505 (g : w234091 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ v930599 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem w523857 {g : w234091 p m} {j : Fin d → ℕ} {N : w943200 p m} : v930599 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem w261879 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem w707265 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : w234091 p m, w666990.w231743 h d ∧ ∀ l : Fin d, v099498 h l = v663444 l - c l • v663444 l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (w617383 p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have w305471 : ∀ l : Fin d, ψ (v663444 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have w278090 : ∀ l, d ≤ l → ψ (v663444 l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (v663444 l₀)) := by simp [w305471, h₀]
  refine ⟨w703576.w269636 ψ (v663444 l₀) unit (eventually_atTop.2 ⟨d, w278090⟩),
    w703576.w250638 _ _ w278090 (w703576.w164886 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [v099498, w703576.w539349, w305471, neg_smul, sub_eq_add_neg]

theorem w596705 (g : w234091 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : w234091 p m, w666990.w231743 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, w660186, hfr⟩ := w707265 l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have w043798 : ∀ l : Fin d, v099498 (g * h) l = v099498 g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • v099498 g l₀ :=
    fun l => by rw [show v099498 (g * h) l = g.1 (v099498 h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, w660186, fun l => ?_⟩
  rw [gen, w043798, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem w801137 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : w943200 p m} {v : w617383 p m}
omit [Fact p.Prime]

theorem w168708 (w511153 : N₁ ⋖ N) (w573381 : v ∈ N) (hv₁ : v ∉ N₁) {x : w617383 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (w511153.eq_or_eq lt.le (sup_le w511153.le ((Submodule.span_singleton_le_iff_mem _ _).2 w573381))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem w465401 (w511153 : N₁ ⋖ N) (w573381 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := w168708 w511153 (N.smul_mem _ w573381) hp w573381
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, w261879, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem w933655 {g : w234091 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : w943200 p m} (w511153 : N₁ ⋖ v930599 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = v930599 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, w261879])
  set j' := Function.update j l₀ (j l₀ - 1)
  have w118672 : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : v930599 g j' ≤ N₁ := w523857.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ w465401 w511153 (w809505 g j l)
    · exact (w118672 l hl).symm ▸ h l hl
  have span : v930599 g j ≤ v930599 g j' ⊔ .span _ {gen g j l₀} := w523857.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (w118672 l hl ▸ w809505 g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (w511153.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases w801137 c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (w809505 g j' l₀))

theorem w005695 {g : w234091 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : w943200 p m} (w511153 : N₁ ⋖ v930599 g j) :
    ∃ (h : w234091 p m) (l₀ : Fin d), w666990.w231743 h d ∧ 0 < j l₀ ∧ v930599 g j = v930599 (g * h) j ∧
      N₁ = v930599 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt w523857.2 w511153.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := w168708 w511153 (w809505 g j l₀) h₀ (w809505 g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ w401332 w029025 using choice
  obtain ⟨h, w660186, hgen⟩ := w596705 g hj l₀ χ (χ₀ l₀ rfl) w401332
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have w118672 : v930599 g j = v930599 (g * h) j := le_antisymm
    (w523857.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (w809505 _ j l) (Submodule.smul_mem _ _ (w809505 _ j l₀)))
    (w523857.2 fun l => hgen l ▸ sub_mem (w809505 g j l) (Submodule.smul_mem _ _ (w809505 g j l₀)))
  obtain ⟨pos, eq⟩ := w933655 hj (w118672 ▸ w511153) (fixed ▸ h₀) fun l hl => hgen l ▸ w029025 l hl
  exact ⟨h, l₀, w660186, pos, w118672, eq⟩

end w357961.w560388.w901268
