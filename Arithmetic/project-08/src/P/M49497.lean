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
def w876548 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def w975152 (D i : ℕ) (p : w049791) (x x' w s q C : ℕ) : Prop := ∀ (J w613442 : Type) [Fintype J] [Fintype w613442] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card w613442 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ w859874 : ((J × (Bool ⊕ w613442) ⊕ J × w433119 x' w) ⊕ (J × w426015 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → w654877,
  w516496 (C * N * (s + w)) w859874 ∧ (∀ z, w988864 i (i + 1) (w859874 z) ∧ w225675 D (w859874 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ w613442) → F, w071100 (fun j k => c (j, k)) →
    v860484 D i p (2 * N) (N * (x * w)) (fun z : J × w433119 x' w → F => v777704 (∀ a b, v244647 (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => w859874 (Sum.elim (Sum.elim c z) y) * w682678 y) (fun _ y => w876548 y) ∧
    (∀ z y, w859874 (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * w876548 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, w859874 (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × w426015 x → F, v468098 (fun r : J × w433119 x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w859874 (Sum.elim (Sum.elim c z) y) * w682678 y)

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

private lemma w172812 {w613442 : Type} [Fintype w613442] {x k τ C w : ℕ} (h1 : card w613442 ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (v518328.w412838 w613442 (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (w678403 _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma w057475 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (w247127 : C + 99 * τ ≤ w) :
    card (w426015 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (v518328.w435135 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (v518328.w812906 (Bool ⊕ Fin (2 * x + 1)) × v518328.w809348 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (v518328.w632775 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (v518328.w632775 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have w747348 : card (v518328.w632775 (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have w583709 : card (w426015 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have w462446 : card (v518328.w812906 (Bool ⊕ Fin (2 * x + 1)) × v518328.w809348 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have w810668 : k + 1 + card (v518328.w435135 (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have w623347 : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have w355749 := Nat.mul_le_mul_left (50 * a) w810668
  have w331617 := Nat.mul_le_mul_right ((x + 1) * w) a1
  have w709898 := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have w069654 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, w069654]
  constructor <;> linarith

private lemma w159855 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : w049791) (x' w s : ℕ), x' ≤ x →
    v905648 D i p x x' w s → w975152 D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ v518328.v639489 M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, w800264, w029086, w771673⟩ J w613442 _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have w247127 : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (w433119 x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := w172812 (x := x) h3 h4 (by omega) w247127
  obtain ⟨g₀, hg₀⟩ := hM ▸ w796764 (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : v518328.v166225 D i p ((x + 1) * w) A := ⟨fun b a θ y h => (w800264 b a θ y h).1, fun b a θ y h => (w800264 b a θ y h).2,
    w029086, fun a => (w771673 a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := w057475 (s := s) hL h4 a1 hC w247127
  refine ⟨E.w859874 g M A, w550935 (v518328.w534861 E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (v518328.w951914 E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c w573381 => ?_⟩
  obtain ⟨μ, hμ⟩ := v518328.w552820 w573381
  refine ⟨(v518328.w774524 E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), v518328.w352854 E g M hk hn host hμ,
    v518328.w990169 E g M hk hn host hμ, fun α => (v518328.w926586 E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := w159855 hq hx (hμ.w257116 (g := g) (D := M) E.e₄ E.e₅ (v518328.w057762 g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.w312980 hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end w357961.v810778
