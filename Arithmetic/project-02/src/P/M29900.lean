import P.M45712
import P.M72967
import P.M64888

noncomputable section

namespace w439130.w618655

open Module NumberField IsDedekindDomain w285463 w893729 w893729.w052580

def w841752 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) S (a : ℝ), 2 ≤ C.w236986 →
  C.w392824 S → finrank ℚ F * A (C.w236986 + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ w486150 (8 * C.w236986 - 8) z G ∧ w338772 G ≤ bound S a a a

theorem w841752.mono {A : ℕ → ℕ} (c : Computable A) (h : w841752 A) :
    ∃ B, Computable B ∧ Monotone B ∧ w841752 B := by
  obtain ⟨B, w010438, w734432, le⟩ := w733139.w366159 c
  refine ⟨B, w010438, w734432, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.w236986 + finrank ℚ F) ≤ B (C.w236986 + finrank ℚ F) := le _
  gcongr

theorem w841752.w288024 {A : ℕ → ℕ} (c : Computable A) (h : w841752 A) : w660504 := by
  obtain ⟨B, w010438, w734432, h⟩ := h.mono c
  have w144969 := w733139.w366159 w010438
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.w236986 + d)) two good (by
    have := w734432 (Nat.add_le_add_left deg C.w236986)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem w446613 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w816716 {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem w558570 {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : w117800 g d ε A) : w117800 g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ w446613
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * v885041 C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : v885041 C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (w816716 fin fun l => by have := n l; gcongr)) le_rfl

theorem w168218 (s : w019237) (f : w002254) (h : w374723) : w749546 := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => w558570 le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.w408426, this.w717044, this.w814668⟩

theorem w717754 (e : w990102) (f : w002254) (h : w979106) {A : ℕ → ℕ} (c : Computable A)
    (p : w841752 A) : w847361 := by
  obtain ⟨B, w010438, w734432, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (w010438.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm w456816 => ?_⟩
  have e1 : v885041 C = v259673 C := funext fun l => (e F C l).1.symm
  rw [e1] at w456816 ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (w456816 l hl)
  have D := w446613 (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have w277002 : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.w236986 + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := w734432 (Nat.add_le_add_left deg C.w236986)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 w277002]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) w277002
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end w439130.w618655
