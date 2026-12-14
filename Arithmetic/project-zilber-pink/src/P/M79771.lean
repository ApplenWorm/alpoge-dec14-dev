module

public import P.M30288
public import P.M89896
import P.M79016
import P.M46504

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {F : Flat} {I : Finset w656522} {E : Finset ℝ}

section context
open w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem w772941 {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
    (hs : s.v225906 Q) (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q :=
  w621117.w772941 hs hs'

private theorem w143035 (hE : ∀ a ∈ E, 0 < a) : v349236 I E w142571.v665726 :=
  ⟨⟨⟨∅, w359708.w413883⟩, fun t ht => by simp [w359708.v036177, ht]⟩,
    w359708.w423538 w359708.w413883 (empty_subset I), hE,
    fun s t hs hst _ => by simp [w359708.v036177, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem w404291 (x : w142571 w656522) : x.add w142571.v665726 = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [w142571.add, w359708.v036177, ht]

private theorem w928997.w194887 (Φ : w928997 F I E) (p : ℕ × ℕ) : w683969 (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.w254167 p S).trans (F.w385255 _)

private theorem w928997.w276041 {I₁ I₂ : Finset w656522} (hd : Disjoint I₁ I₂)
    (Φ : w928997 F (I₁ ∪ I₂) E) {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
    (hs : s.v225906 (v349236 (I₁ ∪ I₂) E)) (hs' : s'.v225906 (v349236 (I₁ ∪ I₂) E))
    (h : s.w662836 I₁) {x' x'' : w142571 w656522} (hx' : v349236 (I₁ ∪ I₂) E x') (h' : x'.w892331 I₂)
    (hx'' : v349236 (I₁ ∪ I₂) E x'') (h'' : x''.w892331 I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      w926334 (Φ.Φ p) ((s.w809305 fun x => x.add x').v078602 s') (I₁ ∪ I₂) p.2 p.1 -
      w926334 (Φ.Φ p) ((s.w809305 fun x => x.add x'').v078602 s') (I₁ ∪ I₂) p.2 p.1)
      w652370 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [w926334]
  have w713276 : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (w731238.v221347 hj).some), by simp [w297075, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := w053928 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := w053928 (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((w165876 K₁ K₁').add (w165876 K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [w166800 (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (w822257 _ (s.w809305 fun x => x.add x') s' hj' (w713276 _ hj'))
    (w822257 _ (s.w809305 fun x => x.add x'') s' hj' (w713276 _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.w194887 p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.w194887 p))

end context

theorem w928997.w104765 (Φ : w928997 F I E) : w940818 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.w809305 (fun x => x.add w142571.v665726) = s := by
    cases s
    simp [w911996.w809305, w404291]
  have w573381 : (s.w809305 fun x => x.add x').v225906 (v349236 (K ∪ I₂) E) :=
    ⟨fun i => w535423 (hs.1 i) hx', hs.2⟩
  have t := Φ.w276041 hK hs hs' (fun i => w359708.w423538 (h i) hK') hx' h'
    (w143035 hx'.2.2.1) (w359708.w423538 w359708.w413883 (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.w168369 (w772941 w573381 hs')).sub
    (Φ.w168369 (w772941 hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end w357961.v174784
