module

public import P.M72781

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G w865836 w536022 L Y P : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def v133105 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure w862380 (H G w536022 L Y : Type) where
  w842519 : ((w559729 ⊕ w536022) ⊕ H × L → F) → w654877
  w934137 : H → ((w559729 ⊕ w536022) ⊕ L ⊕ (Bool × G) × Y → F) → w654877
  good : ∀ c y, c fail ≠ 1 → w842519 (Sum.elim c y) = 1

variable (T : w862380 H G w536022 L Y) (fl : G → Equiv.Perm H)

def w862380.w683382 (c : w559729 ⊕ w536022 → F) (x : H × L → F) (u : (H × G) × Y → F) : w654877 :=
  T.w842519 (Sum.elim c x) * ∏ v, T.w934137 v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (v133105 fl v p.1, p.2)))
def w862380.w917848 (κ : ℕ) (s : w599270) (X : w865836 → H × L → F) : w654877 :=
  ∑ c : w865836 → w559729 ⊕ w536022 → F, v777704 (w266442 κ s c) * ∏ b, ∑ u, T.w683382 fl (c b) (X b) u

def w862380.w117678 (c : w865836 → w559729 ⊕ w536022 → F) (sl : Fin (2 * κ) → H × L → F) : w654877 :=
  ∑ y : w865836 × H × L → F, v777704 ((∀ q : w865836 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = v844889 (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.w842519 (Sum.elim (c b) fun p => y (b, p))

lemma w862380.w517605 {c : w865836 → w559729 ⊕ w536022 → F} (h : w266442 κ none c) (X : w865836 → H × L → F) :
    T.w117678 (κ := κ) c (fun i => v844889 (fun b => c b fail = 1) X i) = ∏ b, T.w842519 (Sum.elim (c b) (X b)) := by
  let := Val.v509967
  let y₀ : w865836 × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : w865836 × H × L → F, ((∀ q : w865836 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      v844889 (fun b => c b fail = 1) X i = v844889 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : v857391 (fun b => c b fail = 1) q.1 < 2 * κ :=
          (w860225 (S := fun b => c b fail = 1) hq).trans_le (by convert h.w117086)
        have := h2 ⟨_, hlt⟩
        rw [w329456 (S := fun b => c b fail = 1) hq, w329456 (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold v844889
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [w862380.w117678, key, w967944]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev w412838 (κ : ℕ) (H w865836 w536022 L P : Type) := w865836 × (w559729 ⊕ w536022) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : w412838 κ H w865836 w536022 L P)
def w862380.v485831 (Θ : P → F) : w654877 :=
  v777704 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (v777704 (w266442 κ none fun b k => Θ (e (.inl (b, k)))) *
    T.w117678 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def w862380.v272779 (v : H) (Θ : P → F) (x : w865836 → L → F) (w : w865836 → (Bool × G) × Y → F) : w654877 :=
  v777704 (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = v844889 (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.w934137 v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma w862380.ring (X : w865836 → H × L → F) :
    ∑ u : w865836 → (H × G) × Y → F, ∑ Θ : P → F, T.v485831 e Θ *
      ∏ v, T.v272779 e v Θ (fun b l => X b (v, l)) (fun b p => u b (v133105 fl v p.1, p.2)) = T.w917848 fl κ none X := by
  rw [sum_comm]
  let Φ : (w865836 × (w559729 ⊕ w536022) ⊕ Fin (2 * κ) × H × L → F) → w654877 := fun a =>
    v777704 (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = v844889 (fun b => a (.inl (b, fail)) = 1) X i) *
      (v777704 (w266442 κ none fun b k => a (.inl (b, k))) * T.w117678 (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : w865836 → (H × G) × Y → F, ∏ b, ∏ v, T.w934137 v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (v133105 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : w865836 → (H × G) × Y → F, T.v485831 e Θ *
      ∏ v, T.v272779 e v Θ (fun b l => X b (v, l)) (fun b p => u b (v133105 fl v p.1, p.2)) =
      v777704 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [w862380.v485831, w862380.v272779, Φ, prod_mul_distrib, w781523, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, w279204 (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = v844889 (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : w865836 → Prop) i v l, v844889 S (fun b l => X b (v, l)) i l = v844889 S X i (v, l) := fun S i v l => by
        unfold v844889; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [w605539 0 e e.injective Φ, w968454, w862380.w917848, ← w058609]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [w058609 fun sl : Fin (2 * κ) → H × L → F => v777704 (∀ i : Fin (2 * κ), sl i =
    v844889 (fun b => c (b, fail) = 1) X i) * (v777704 (w266442 κ none fun b k => c (b, k)) * T.w117678 (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => v844889 (fun b => c (b, fail) = 1) X i), w967944]
  by_cases hc : w266442 κ none fun b k => c (b, k)
  · rw [T.w517605 hc, mul_assoc, w763400 fun b (u : (H × G) × Y → F) => ∏ v, T.w934137 v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (v133105 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [w862380.w683382, mul_sum]
  · simp only [w689352 hc, zero_mul]

def w591428 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma w936349 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : w591428 fl) (i₀ : G) (f : H → Z → w654877) :
    ∑ θ : H × G → Z, ∏ v, (v777704 (∀ p, θ (v133105 fl v p) = θ (v133105 fl v (false, i₀))) * f v (θ (v133105 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra w713276
  have h1 : ∀ v p, θ (v133105 fl v p) = θ (v, i₀) := fun v =>
    w703454 (left_ne_zero_of_mul fun h0 => w713276 (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [v133105, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end w357961.v810778.w047098
