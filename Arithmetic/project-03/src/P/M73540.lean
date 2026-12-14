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
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset w656522} {j : ℕ}
  (φ : w315049 (w992292 E))

abbrev w681105 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) : ℝ :=
  φ.w167355 (w158275 s I E j) (w219733 s I E j)

theorem w154339 {s : w911996 w656522 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (w297075 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (w731238.v221347 hj).some), Int.cast_ne_zero.2 hi⟩

theorem w353219 {s : w911996 w656522 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : w158275 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := w154339 (E := E) h hj
  exact Function.ne_iff.2 ⟨w315550 s I E j r i ω, (w693706.w465600 r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem w204835 [DecidableEq ρ] [Nonempty ρ] {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem w043675 {s : w911996 w656522 ρ κ} {σ : w911996 w656522 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (w573381 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : w681105 φ σ I j = w681105 φ s I j := by
  rw [w681105, w681105, ← w972494, ← w972494]
  refine (v394223.w295535 (N := w297075 σ I E j) (N' := w297075 s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (w573381 _ _)) ?_ (w154339 hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra w713276
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 w713276)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [w297075, w315550, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [w297075, w315550, w219733, hx, hβ]

def v208223 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    w911996 w656522 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.v078602 s').x, (s.v078602 s').β⟩

theorem w455326 {s : w911996 w656522 ρ κ} (s' : w911996 w656522 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (v208223 s s' s.v 0) I j = w681105 φ s I j := by
  refine w043675 φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [v208223]

theorem w471247 (s : w911996 w656522 ρ κ) {s' : w911996 w656522 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (v208223 s s' 0 s'.v) I j = w681105 φ s' I j := by
  refine w043675 φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [v208223]

private theorem w518437 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') :
    w158275 (s.v078602 s') I E j = w158275 (v208223 s s' s.v 0) I E j + w158275 (v208223 s s' 0 s'.v) I E j := by
  funext z
  simp only [w158275, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = w315550 (s.v078602 s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [v208223, w911996.v078602, w911996.v108763]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem w564075 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.v078602 s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem w667810 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (w681105 φ (s.v078602 s') I j / φ.G) ≤
      Real.exp (w681105 φ s I j / φ.G) + Real.exp (w681105 φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then w158275 (v208223 s s' s.v 0) I E j else w158275 (v208223 s s' 0 s'.v) I E j
  have hT : ∑ b, T b = w158275 (s.v078602 s') I E j := by simp [T, w518437]
  have h := φ.w541328 T (w219733 (s.v078602 s') I E j) le_rfl hG (hT ▸ w353219 (w564075 (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← w455326 φ s' hs hj, ← w471247 φ s hs' hj]
  rfl

theorem w810985 {M : Type} [Fintype M] {S : Finset (w992292 E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : w911996 w656522 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (w691570 ho m₀ (w297075 s I E j)).val φ (.inl false) (fun a => w219733 s I E j (.inl false) a.1) =
      w681105 φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (w833929 φ ho m₀ (w154339 hs hj) _).trans (congrArg (· + _) (w972494 φ s))

theorem w238087 {s : w911996 w656522 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (s.v078602 s) I j = w681105 φ s I j + φ.g univ * Real.log 2 := by
  have h := w810985 φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, w681105, ← w972494]
  refine (v394223.w295535 (N := w297075 (s.v078602 s) I E j) (N' := w691570 (mem_univ _) false (w297075 s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((w154339 hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [w691570, w297075, w315550, w911996.v078602, w911996.v108763]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def w592126 : w992292 E → w152394 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem w890700 (s : w911996 w656522 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 w656522 ρ' κ') (hs : (s.v078602 s').v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (s.v078602 s') I j ≤ w681105 φ (s.v108763 u s') I j := by
  refine w946107 φ w592126 1 (fun x hx => ?_) (fun x => ?_) (w353219 hs hj) _
  · obtain ⟨r, i, ω, rfl, w573381⟩ := w693706.w049097 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, w592126, w315550, w911996.v108763] at w573381 ⊢
  by_cases hx : ∃ r i ω, x = w315550 (s.v078602 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [w693706.w465600, show w158275 (s.v108763 u s') I E j (w315550 (s.v078602 s') I E j r i ω) = _ from
      w693706.w465600 r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, w592126, w315550, w911996.v078602, w911996.v108763]
  · have h0 (w : Matrix ρ κ' ℤ) : w158275 (s.v108763 w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := w693706.w049097 h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end w357961.v174784.w621117
