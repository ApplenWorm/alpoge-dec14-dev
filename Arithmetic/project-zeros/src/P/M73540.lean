module

public import P.M68316
public import P.M79016
import P.M96105
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w621117
open w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset w656522} {j : ℕ}
  (φ : w315049 (w992292 E))

abbrev w681105 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) : ℝ :=
  φ.w167355 (w158275 s I E j) (w219733 s I E j)

theorem w154339 {s : w911996 w656522 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (w297075 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := w731238.v221347 hj
  exact ⟨(r, i, ω), by simpa [w297075] using hi⟩

theorem w353219 {s : w911996 w656522 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : w158275 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := w154339 (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (w693706.w465600 r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem w204835 [DecidableEq ρ] [Nonempty ρ] {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop}
    (hs : s.v225906 Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem w043675 {s : w911996 w656522 ρ κ} {σ : w911996 w656522 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (w573381 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ σ I j = w681105 φ s I j := by
  simp only [w681105, ← w972494]
  refine .symm (v394223.w295535 φ (.inl false)
    (fun u : ρ × κ × w731238 I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (w154339 hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [w297075] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [w297075, w573381]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [w297075, w315550, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [w297075, w315550, w219733, hx, hβ]

def v208223 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    w911996 w656522 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.v078602 s').x, (s.v078602 s').β⟩

theorem w455326 {s : w911996 w656522 ρ κ} (s' : w911996 w656522 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (v208223 s s' s.v 0) I j = w681105 φ s I j :=
  w043675 φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [v208223])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem w471247 (s : w911996 w656522 ρ κ) {s' : w911996 w656522 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (v208223 s s' 0 s'.v) I j = w681105 φ s' I j :=
  w043675 φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [v208223])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem w518437 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') :
    w158275 (s.v078602 s') I E j = w158275 (v208223 s s' s.v 0) I E j + w158275 (v208223 s s' 0 s'.v) I E j := by
  funext z
  simp only [w158275, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      w315550 (v208223 s s' v v') I E j r i ω = w315550 (s.v078602 s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [v208223, w911996.v078602, w911996.v108763]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem w564075 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.v078602 s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem w667810 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (w681105 φ (s.v078602 s') I j / φ.G) ≤
      Real.exp (w681105 φ s I j / φ.G) + Real.exp (w681105 φ s' I j / φ.G) := by
  have h := φ.w541328
    (fun b => bif b then w158275 (v208223 s s' s.v 0) I E j else w158275 (v208223 s s' 0 s'.v) I E j)
    (w219733 (s.v078602 s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← w518437] at h
  rw [← w455326 φ s' hs hj, ← w471247 φ s hs' hj]
  exact ((h (w353219 (w564075 (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem w810985 {M : Type} [Fintype M] {S : Finset (w992292 E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : w911996 w656522 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (w691570 ho m₀ (w297075 s I E j)).val φ (.inl false)
      (fun a => w219733 s I E j (.inl false) a.1) =
      w681105 φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [w833929 φ ho m₀ (w154339 hs hj) (w219733 s I E j (.inl false)), w972494]

theorem w238087 {s : w911996 w656522 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (s.v078602 s) I j = w681105 φ s I j + φ.g univ * Real.log 2 := by
  have h := w810985 φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, w681105, ← w972494]
  refine .symm (v394223.w295535 φ (.inl false)
    (fun p : (ρ × κ × w731238 I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((w154339 hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [w297075, w911996.v078602, w911996.v108763]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [w297075, w691570, w315550, w911996.v078602, w911996.v108763]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def w592126 : w992292 E → w152394 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem w890700 (s : w911996 w656522 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 w656522 ρ' κ')
    (hs : (s.v078602 s').v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (s.v078602 s') I j ≤ w681105 φ (s.v108763 u s') I j := by
  refine w946107 φ w592126 1 (fun x hx => ?_) (fun x => ?_) (w353219 hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := w693706.w049097 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, w592126, w315550, w911996.v108763]
  by_cases hx : ∃ r i ω, x = w315550 (s.v078602 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [w693706.w465600, show w315550 (s.v078602 s') I E j r i ω =
      w315550 (s.v108763 u s') I E j r i ω from rfl, w693706.w465600]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, w592126, w315550, w911996.v078602, w911996.v108763]
  rw [show w158275 (s.v108763 u s') I E j x = 0 from ?_, show w158275 (s.v078602 s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := w693706.w049097 h
    <;> exact hx ⟨r, i, ω, e⟩

end w357961.v174784.w621117
