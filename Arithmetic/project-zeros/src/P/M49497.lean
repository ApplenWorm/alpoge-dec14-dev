module

public import P.M72641
public import P.M21893
public import P.M55284
import P.M92246

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev w426015 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def w876548 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def w975152 (D i : ℕ) (p : w049791) (x x' w s q C : ℕ) : Prop :=
  ∀ (J w613442 : Type) [Fintype J] [Fintype w613442] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card w613442 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ w859874 : ((J × (Bool ⊕ w613442) ⊕ J × w433119 x' w) ⊕ (J × w426015 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → w654877,
  w516496 (C * N * (s + w)) w859874 ∧ (∀ z, w988864 i (i + 1) (w859874 z) ∧ w225675 D (w859874 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ w613442) → F, w071100 (fun j k => c (j, k)) →
    v860484 D i p (2 * N) (N * (x * w))
      (fun z : J × w433119 x' w → F => v777704 (∀ a b, v244647 (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => w859874 (Sum.elim (Sum.elim c z) y) * w682678 y) (fun _ y => w876548 y) ∧
    (∀ z y, w859874 (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * w876548 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, w859874 (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × w426015 x → F, v468098 (fun r : J × w433119 x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) *
        (w859874 (Sum.elim (Sum.elim c z) y) * w682678 y)

private def w678403 (R : Type) : v518328.w812906 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ v518328.w812906 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma w172812 {w613442 : Type} [Fintype w613442] {x k τ C w : ℕ} (h1 : card w613442 ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (v518328.w412838 w613442 (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (w678403 _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma w057475 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (w247127 : C + 99 * τ ≤ w) :
    card (w426015 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (v518328.w435135 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (v518328.w812906 (Bool ⊕ Fin (2 * x + 1)) ×
        v518328.w809348 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (v518328.w632775 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (v518328.w632775 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have w705478 : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have w754179 : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have w971503 := Nat.mul_le_mul w754179 (show τ + C + 2 + w ≤ 3 * w by omega)
  have w101995 := Nat.mul_le_mul w754179 (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have w643057 := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have w524708 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma w159855 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : w049791) (x' w s : ℕ), x' ≤ x →
    v905648 D i p x x' w s → w975152 D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ v518328.v639489 (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, w427030, w848249, w133273⟩ J w613442 _ _ N k τ w513829 hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ v518328.v639489 (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have w821773 : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have w247127 : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := w172812 (x := x) hK hk w821773 w247127
  obtain ⟨g, hg⟩ := w796764 (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := w513829.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (w433119 x' w) : ℝ) = x' * w := by simp [w433119]
  have hL : card (w433119 x' w) ≤ x * w := by simpa [w433119] using Nat.mul_le_mul_right w hx
  have hH : v518328.v166225 D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (w427030 b a θ y h).1,
    fun b a θ y h => (w427030 b a θ y h).2, w848249, fun a => (w133273 a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, w344415⟩ := w057475 (s := s) hL hk a1 hC w247127
  refine ⟨E.w859874 g' _ A, (v518328.w534861 E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul w513829 hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (v518328.w951914 E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul w513829 w344415).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := v518328.w552820 hc
  refine ⟨(v518328.w774524 E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul w513829 hL),
    v518328.w352854 E g' _ hk' hn hH hμ, v518328.w990169 E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (v518328.w926586 E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := w159855 (w := w) hq hx
    (hμ.w257116 E.e₄ E.e₅ (v518328.w057762 g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.w312980 (g := g') hg').trans w513829)
  rw [eL]; linarith

end
end w357961.v810778
