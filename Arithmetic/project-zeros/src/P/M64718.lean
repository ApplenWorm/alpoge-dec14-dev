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
  classical
  let _ : Val := Val.v509967
  have key : ∀ y : w865836 × H × L → F, ((∀ q : w865836 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), v844889 (fun b => c b fail = 1) X i = v844889 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨v857391 (fun b => c b fail = 1) b, (w860225 (S := fun b => c b fail = 1) hb).trans_le (by convert h.w117086)⟩
        simp only [w329456 (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [w268846, w268846]
      exact congrFun (w567012 fun j hj => by simp [hj]) _
  simp only [w862380.w117678, key, w967944]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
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
  classical
  let _ : Val := Val.v509967
  let Ψ : (w865836 → w559729 ⊕ w536022 → F) → (Fin (2 * κ) → H × L → F) → w654877 := fun c sl =>
    v777704 (sl = fun i : Fin (2 * κ) => v844889 (fun b => c b fail = 1) X i) * (v777704 (w266442 κ none c) * (T.w117678 c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.w934137 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (v133105 fl v p.1, p.2)))))
  have hS : ∀ (S : w865836 → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = v844889 S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => v844889 S X i := by
    intro S sl
    simp only [funext_iff, w268846, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : w865836 → w559729 ⊕ w536022 → F, (∑ u : w865836 → (H × G) × Y → F, ∏ v, ∏ b,
      T.w934137 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (v133105 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.w934137 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (v133105 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (w763400 (X := fun _ : w865836 => (H × G) × Y → F) fun b w => ∏ v,
        T.w934137 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (v133105 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : w865836 → (H × G) × Y → F, T.v485831 e Θ *
      ∏ v, T.v272779 e v Θ (fun b l => X b (v, l)) (fun b p => u b (v133105 fl v p.1, p.2)) =
      v777704 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [w862380.v272779, Finset.prod_mul_distrib, w781523]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      w279204 (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, w862380.v485831]
    ring
  have hD : ∀ c : w865836 → w559729 ⊕ w536022 → F, ∑ sl, Ψ c sl = v777704 (w266442 κ none c) * ∏ b, ∑ u, T.w683382 fl (c b) (X b) u := by
    intro c
    simp only [Ψ, w967944]
    by_cases h : w266442 κ none c
    · rw [T.w517605 h X]
      congr 1
      simp only [w862380.w683382, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [w689352 h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, v777704 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : w865836 × (w559729 ⊕ w536022) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        w605539 (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : w865836 × (w559729 ⊕ w536022) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := w968454 _
    _ = ∑ c' : w865836 × (w559729 ⊕ w536022) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => w058609 fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := w058609 fun c => ∑ sl, Ψ c sl
    _ = T.w917848 fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def w591428 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma w936349 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : w591428 fl) (i₀ : G) (f : H → Z → w654877) :
    ∑ θ : H × G → Z, ∏ v, (v777704 (∀ p, θ (v133105 fl v p) = θ (v133105 fl v (false, i₀))) * f v (θ (v133105 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra w713276
    apply hθ
    have w573381 : ∀ v p, θ (v133105 fl v p) = θ (v133105 fl v (false, i₀)) := fun v =>
      w703454 (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 w713276 v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => w573381 v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := w573381 (fl i v) (true, i)
      simp only [v133105, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [w147641]

end
end w357961.v810778.w047098
