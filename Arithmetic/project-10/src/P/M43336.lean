module

public import P.M65319
public import P.M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w113337
open v746865 v747052.Sub Matrix

structure w467740 (A : v746865) (σ : w584766) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.v968609 (S J)
  w456294 : w493815 σ fun J => Fintype.card (ι J)
attribute [instance] w467740.fin

variable {A : v746865} {σ : w584766} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace w467740
abbrev v460876 (X : w467740 A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem w551685 (X Y : w467740 A σ) : w493815 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.w456294.add Y.w456294
theorem w615275 (X : κ → w467740 A σ) : w493815 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using w493815.v078602 Finset.univ fun i => (X i).w456294

@[reducible] def top (A : v746865) (σ : w584766) (ρ : Type) [Fintype ρ] : w467740 A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => w515103, w363778 σ _⟩
@[reducible] def v678372 (X Y : w467740 A σ) : w467740 A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => w550236 (X.S J) (Y.S J), fun J => w999643 (X.word J) (Y.word J), w551685 X Y⟩
@[reducible] def v754757 (X : κ → w467740 A σ) : w467740 A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).v663963 (w996693 ℚ (Sigma.mk i)),
    fun J => w259242 fun i => w258868 _ ((X i).word J), w615275 X⟩

theorem v266291 {X : κ → w467740 A σ} {J : ℕ} {x} :
    x ∈ ((v754757 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (w942522 (M := A.M.tov747052)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact w336600
end w467740

def w270753 {X : κ → w467740 A σ} (t : ∀ i, (X i).v460876 ρ) : (w467740.v754757 X).v460876 ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem w108886 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    v089970 A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, v089970 A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [w830422, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem w810349 {X : κ → w467740 A σ} (t : ∀ i, (X i).v460876 ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    v089970 A.M.W (w270753 t J) x = ∑ i, v089970 A.M.W (t i J) fun a => x ⟨i, a⟩ := w108886 (fun i => t i J) x

open Classical in
def w893033 (σ : w584766) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := w990057 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem w883114 (φ : ℝ) (J : ℕ) (k j : ρ) : w893033 σ ρ φ J k j = if k = j then w990057 (σ.u J) (-φ) else 0 := by
  simp [w893033, one_apply]

theorem w808132 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : v089970 A.M.W (w893033 σ ρ φ J) x = w990057 (σ.u J) (-φ) • x := by
  classical
  rw [w893033, w744018, v834731]

def w197264 (a : ℝ) (X' : w467740 A σ) (t' : X'.v460876 ρ) (X : w467740 A σ) (t : X.v460876 ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, w771498 σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    v089970 A.M.W (g J) x ∈ (X.S J).1 ∧ v089970 A.M.W (t' J) x = v089970 A.M.W (t J) (v089970 A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : w467740 A σ} {t : X.v460876 ρ} {t' : X'.v460876 ρ} {t'' : X''.v460876 ρ} {s : Y.v460876 ρ}

theorem w197264.w014386 (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ v089970 A.M.W (t' J) x = v089970 A.M.W (t J) (x ∘ f J)) : w197264 0 X' t' X t :=
  ⟨_, w610339 f, .of_forall fun J x hx => by simpa only [w491894] using h J x hx⟩

theorem w197264.v712382 {t t' : X.v460876 ρ} (h : ∀ J, t' J = t J) : w197264 0 X t' X t :=
  .w014386 (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem w197264.v419109 (X : w467740 A σ) (t : X.v460876 ρ) : w197264 0 X t X t := .v712382 fun _ => rfl

theorem w197264.mono (h : w197264 a X' t' X t) (le : a ≤ b) : w197264 b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem w197264.trans' (h' : w197264 a X'' t'' X' t') (h : w197264 b X' t' X t) : w197264 (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.w456294 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [w963817, e']
  exact h _ m'

theorem w197264.trans (h' : w197264 a X'' t'' X' t') (h : w197264 0 X' t' X t) : w197264 a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem w197264.v665726 : w197264 a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, w887300, .of_forall fun J x _ => by simp⟩

theorem w197264.add {t₁ t₂ : X'.v460876 ρ} (h₁ : w197264 a X' t₁ X t) (h₂ : w197264 a X' t₂ X t) :
    w197264 a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [w228837, w228837, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem w197264.v078602 {I : Type} (s : Finset I) {t' : I → X'.v460876 ρ} (h : ∀ i, w197264 a X' (t' i) X t) :
    w197264 a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using w197264.v665726
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem w197264.v464556 {t t' : X.v460876 ρ} {c : ℕ → ℚ} (hc : w874599 σ a c) (h : ∀ J, t' J = c J • t J) :
    w197264 a X t' X t := by
  refine ⟨_, add_zero a ▸ (w610339 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, w744018, w744018, w491894, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem w197264.mul [Fintype ρ] (h : w197264 a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    w197264 a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J w513829 x hx => ⟨(w513829 x hx).1, by rw [w963817, w963817, (w513829 x hx).2]⟩⟩

theorem w197264.smul (h : w197264 a X' t' X t) (c : ℕ → ℚ) : w197264 a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J w513829 x hx => ⟨(w513829 x hx).1, by rw [w744018, w744018, (w513829 x hx).2]⟩⟩

theorem w197264.v678372 (h' : w197264 a X' t' X t) (h'' : w197264 a X'' t'' X t) :
    w197264 a (X'.v678372 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.v860718 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := w509559.1 hx
  rw [w015096, w015096, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem w197264.v754757 {X' : κ → w467740 A σ} {t' : ∀ i, (X' i).v460876 ρ} (h : ∀ i, w197264 a (X' i) (t' i) X t) :
    w197264 a (w467740.v754757 X') (w270753 t') X t := by
  choose g n h using h
  refine ⟨_, w771498.v754757 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [w810349, w108886 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (w467740.v266291.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (w467740.v266291.1 hx i)).2⟩

theorem w197264.v088443 (X Y : w467740 A σ) (t : X.v460876 ρ) (s : Y.v460876 ρ) :
    w197264 0 X t (X.v678372 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (w610339 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).v877746, .of_forall fun J x hx => ?_⟩
  have e : v089970 A.M.W (w996693 ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [w830422, w996693]
  rw [e, w015096]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem w197264.v981642 (X Y : w467740 A σ) (t : X.v460876 ρ) (s : Y.v460876 ρ) :
    w197264 0 Y s (X.v678372 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (w610339 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).v877746, .of_forall fun J x hx => ?_⟩
  have e : v089970 A.M.W (w996693 ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [w830422, w996693]
  rw [e, w015096]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem w197264.v926054 (X : κ → w467740 A σ) (t : ∀ i, (X i).v460876 ρ) (i : κ) : w197264 0 (X i) (t i) (w467740.v754757 X) (w270753 t) := by
  classical
  refine ⟨_, (w610339 fun J => Sigma.mk (β := fun i => (X i).ι J) i).v877746, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => v089970 A.M.W (w996693 ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [w830422, w996693]
    · simp [w830422, w996693, h]
  rw [w810349, w467740.v266291]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end w113337
end w357961
