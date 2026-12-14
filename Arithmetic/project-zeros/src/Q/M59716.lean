module
public import Q.M65999
public import Q.M11302

@[expose] public section
namespace v921748.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : w879582 S) {Y : Type} {d : Y → Y → ℝ}
  {N : ℝ × ℝ → ℝ}

include I
lemma w536022.add (h : w536022 S N) (u v) : N (u + v) ≤ N u + N v := by
  simpa using I.w881442 h.1 u 0 (-v)
lemma w536022.v480196 (h : w536022 S N) (v) : N (-v) = N v := by
  simpa using I.comm h.1 0 v

end v921748.M

namespace v921748
open w552359 Filter Topology
variable (K : Type) [Field K]
def Spec (Y : Type) (D : Y → Y → ℝ) : Prop := D ∈ closure (Base K Y)

private lemma w871791 {Y D} (h : D ∈ closure (Base K Y)) (x y) : D x y = D y x :=
  closure_minimal (t := {D : Y → Y → ℝ | D x y = D y x})
    (by rintro _ ⟨V, _, _, _, φ, s, f, -, -, rfl⟩; exact congrArg (s * ·) (v866139 ..))
    (isClosed_eq (by fun_prop) (by fun_prop)) h

theorem w453991 : M.w879582 (Spec K) where
  self h x := closure_minimal (t := {D : _ → _ → ℝ | D x x = 0})
    (by rintro _ ⟨V, _, _, _, φ, s, f, hφ, -, rfl⟩; simp [hφ.w471543])
    (isClosed_eq (by fun_prop) continuous_const) h
  comm h := w871791 K h
  w881442 h := w883780 h
  pull h f := map_mem_closure (f := fun D : _ → _ → ℝ => fun a b => D (f a) (f b))
    (by fun_prop) h (by
      rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s, g ∘ f, hφ, s0, rfl⟩)
  scale h s s0 := map_mem_closure (f := fun D : _ → _ → ℝ => fun a b => s * D a b) (by fun_prop) h
    (by
      rintro _ ⟨V, _, _, _, φ, t, g, hφ, t0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s * t, g, hφ, mul_pos s0 t0, by ext; ring⟩)
  lim F _ e he H := isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => H a b) (Eventually.of_forall he)
  w345583 := fun {Y D} h a c b b' e e' => ⟨D a b + D a c + D a e + D a b' + D a e', fun m v w573381 => by
    obtain ⟨l, hl⟩ := w552359.w345583 (K := K) m v w573381
    refine ⟨l, w799273 (F := fun D => l * D a c + m * D b e) (G := fun D =>
      D a b + D a c + D a e + D a b' + D a e' + max (l * (D a b + D b b' + D b' c) + m * D b' e +
        (v + 1) * D b b') (l * (D a e + D e e' + D e' c) + m * D b e' - v * D e e'))
      h (by fun_prop) (by fun_prop) ?_⟩
    rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
    have := mul_le_mul_of_nonneg_left (hl V φ hφ (g a) (g b) (g c) (g e) (g b') (g e')) s0.le
    simp only [mul_add, mul_max_of_nonneg _ _ s0.le] at this ⊢
    ring_nf at this ⊢
    exact this⟩
  sat := fun {Y D} h => by
    let π : Y ⊕ Y × Y × ℝ → Y := Sum.elim id (·.1)
    let ρ : Y ⊕ Y × Y × ℝ → Y := Sum.elim id (·.2.1)
    obtain ⟨b, hb, h1, h3⟩ := w853519 (s := Base K Y ×ˢ Set.Ioi (0:ℝ)) (a := (D, 0))
      (t := {p : ((Y → Y → ℝ) × ℝ) × (Y ⊕ Y × Y × ℝ → Y ⊕ Y × Y × ℝ → ℝ) |
        p.2 ∈ closure (Base K _) ∧ (∀ u v, p.2 (.inl u) (.inl v) = p.1.1 u v) ∧
        ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, p.2 (.inl x) (.inr (x, y, r)) ≤ r * p.1.1 x y ∧
          p.2 (.inr (x, y, r)) (.inl y) ≤ (1 - r) * p.1.1 x y + p.1.2 ∧
          (∀ r', r ≤ r' → r' ≤ 1 →
            p.2 (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * p.1.1 x y + p.1.2) ∧
          ∀ x' y', p.2 (.inr (x, y, r)) (.inr (x', y', r)) ≤
            (1 - r) * p.1.1 x x' + r * p.1.1 y y' + p.1.2})
      (by
        simp only [Set.ofPred_and, Set.ofPred_forall]
        repeat' first
          | exact isClosed_closure.preimage continuous_snd
          | exact isClosed_le (by fun_prop) (by fun_prop)
          | exact isClosed_eq (by fun_prop) (by fun_prop)
          | apply IsClosed.inter
          | refine isClosed_iInter fun _ => ?_)
      (fun z w a => a.1 (π z) (ρ z) + a.1 (π z) (π w) + a.1 (π w) (ρ w))
      (fun z w => by fun_prop) (by
        rintro ⟨D, ε⟩ ⟨hD, ε0 : 0 < ε⟩
        obtain ⟨d', hd', e1, e2, w694113⟩ := Base.v609327 hD ε0
        have k : ∀ z, d' (.inl (π z)) z ≤ D (π z) (ρ z) := by
          rintro (u | ⟨x, y, r⟩)
          exacts [(e1 u u).le, e2 x y r]
        refine ⟨d', ⟨subset_closure hd', e1, w694113⟩, fun z w => ?_⟩
        obtain ⟨w277002, w747348⟩ := Base.w236842 hd' (fun z => .inl (π z)) z w
        refine ⟨w277002, w747348.trans ?_⟩
        dsimp only
        rw [e1]
        linarith [k z, k w])
      (by rw [closure_prod_eq, closure_Ioi]; exact Set.mk_mem_prod h le_rfl)
    simp only [add_zero] at hb h1 h3
    refine ⟨_, b, .inl, fun x y r => .inr (x, y, r), hb, h1, fun x y r hr => ?_,
      fun x y r hr r' hr' => ?_, fun x y x' y' r hr => (h3 r hr.1 hr.2 x y).2.2.2 x' y'⟩
    · obtain ⟨a1, a2, -⟩ := h3 r hr.1 hr.2 x y
      have := w883780 hb (.inl x) (.inr (x, y, r)) (.inl y)
      simp only [M.v445937, h1] at this ⊢
      constructor <;> linarith
    · rcases le_total r r' with w227885 | w227885
      · rw [abs_of_nonpos (sub_nonpos.2 w227885), neg_sub]
        exact (h3 r hr.1 hr.2 x y).2.2.1 r' w227885 hr'.2
      · rw [abs_of_nonneg (sub_nonneg.2 w227885), w871791 K hb]
        exact (h3 r' hr'.1 hr'.2 x y).2.2.1 r w227885 hr.2

end v921748
