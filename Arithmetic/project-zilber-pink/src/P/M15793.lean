module
public import P.M73675
public import P.M00621
public import P.M90820

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w069596
open w609915
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def v992182 (w297251 : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.w990750 k) (fun _ => w297251)

instance w774482 (w297251 : ℕ) [NeZero w297251] (α : Fin G.n ⊕ Fin 1) : NeZero (v992182 G w297251 α) := by
  rcases α with k | _
  · exact G.w463032 k
  · exact (inferInstance : NeZero w297251)

def w223371 {w297251 : ℕ} (T : w131897 → w778835 D w297251) : (α : Fin G.n ⊕ Fin 1) → w131897 → w778835 D (v992182 G w297251 α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def w185648 {w297251 : ℕ} (T : w131897 → w778835 D w297251) (j : ℕ) : w131897 → 𝓞 L :=
  if j < G.n then fun ω => w136914 b (G.X j ω) else fun ω => w136914 b (T ω)

def w841740 (w297251 : ℕ) : ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D w297251 →+
    ((α : Fin G.n ⊕ Fin 1) → w778835 D (v992182 G w297251 α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem w638104 (w297251 : ℕ) : Function.Surjective (w841740 G w297251) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem w557952 {w297251 : ℕ} [NeZero w297251] (T : w131897 → w778835 D w297251)
    (hT : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    w369767 fun ω α => w223371 G T α ω := by
  have h := w369767.comp hT (w904530 (w841740 G w297251) (w638104 G w297251))
  have e : (fun ω α => w223371 G T α ω) = (w841740 G w297251) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def w287987 : ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.B₀ × w778835 D G.w005243 × (Fin G.N → w778835 D G.w005243 × w778835 D G.B₀) →+
    ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def w339937 : ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.B₀ × w778835 D G.w005243 × (Fin G.N → w778835 D G.w005243 × w778835 D G.B₀) →+
    ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.w005243 where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w815145 : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  w369767.comp G.w405995 (w904530 (w287987 G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem w558079 : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  w369767.comp G.w405995 (w904530 (w339937 G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem w866342 (k : ℕ) : G.B₀ ≤ G.w990750 k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem w596383 {w297251 : ℕ} [NeZero w297251] (T : w131897 → w778835 D w297251)
    (hT : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (w172686 : m ≤ G.B₀)
    (w710219 : m ≤ w297251) :
    ∃ F : w131897 → (Fin (G.n + 1) → w778835 D m), w369767 F ∧ ∀ j : Fin (G.n + 1),
      v780494 (fun ω => F ω j ≠ w909024 b m (w185648 G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / w297251 := by
  have hX := w557952 G T hT
  have hm : ∀ α, m ≤ v992182 G w297251 α := by
    rintro (k | _)
    · exact le_trans w172686 (w866342 G k)
    · exact w710219
  obtain ⟨F', Q, hu, -, he⟩ := w689256 (fun _ => b) hX (v724198.w307206 ()) (v724198.w873154 hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → w778835 D m × (D → Fin (v992182 G w297251 α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → w778835 D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (v992182 G w297251 α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : w369767 fun o α => F' α o :=
    w063112.w812984 (E' := fun o α => Q α o) (w063112.w523873 hu e)
  have w245098 : ∀ α, v780494 (fun o => F' α o ≠ w909024 b m (w136914 b (w223371 G T α o))) ≤
      Fintype.card D * (m : ℝ) / v992182 G w297251 α := by
    intro α
    refine le_trans (v724198.w344807 ?_) (he α)
    intro o w713276 heq
    apply w713276
    rw [heq, w575385, w800462, add_zero, w147857]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    w063112.w523873 hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : w185648 G T j = fun ω => w136914 b (w223371 G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold w185648
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (w245098 _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.w892916) ?_)
    exact_mod_cast w866342 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : w185648 G T G.n = fun ω => w136914 b (w223371 G T (Sum.inr 0) ω) := by
      unfold w185648
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact w245098 _

theorem w695070 (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end w069596
end w883580.Field
