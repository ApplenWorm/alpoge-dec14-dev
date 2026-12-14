module

public import P.M25422

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w258630
variable {T : Type} [Preorder T] (τ : w791443 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem w295901 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.w376597 φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.w469113 (κ := Empty), Matrix.zero_mul] at h

theorem w798958 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.w376597 φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.w469113] at h

theorem w964685 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.w376597 φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem w661156 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (w964685 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := w964685 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def w098372 (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def w826131 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if w098372 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem w053628 {l : T} (h : w098372 𝓛 l) (m : 𝓛) : w826131 𝓛 l m = l := by
  rw [w826131, ite_eq_left h, WithTop.untopD_coe]

theorem w474907 {s : WithTop T} (h : ¬ w098372 𝓛 s) (m : 𝓛) : w826131 𝓛 s m = m.1 := ite_eq_right h

theorem w098372.v178217 {s : WithTop T} (h : w098372 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem w413684 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', w826131 𝓛 s m ≤ w826131 𝓛 s' m' := by
  by_cases h' : w098372 𝓛 s'
  · have hs : w098372 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.v178217
    obtain ⟨l', rfl⟩ := h'.v178217
    exact ⟨m, by rw [w053628 hs, w053628 h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : w098372 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.v178217
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [w053628 hs, w474907 h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [w474907 hs, w474907 h']⟩

def v301926 (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => w826131 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem w725575 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ v301926 τ 𝓛 φ a t := w798958 τ φ _ _

theorem v706818 (a : κ → WithTop T) : v301926 τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (w295901 τ φ _) (w725575 τ 𝓛 φ a 0)

theorem v323162 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    v301926 τ 𝓛 φ a (s * t) ≤ v301926 τ 𝓛 φ a t :=
  τ.w356993 φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem v284961 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : v301926 τ 𝓛 φ a (s * t) ≤ v301926 τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → w826131 𝓛 (a i) m ≤ w826131 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (w413684 (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [v301926, ← e]
  refine τ.w376597 φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem w812774 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    v301926 τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => w826131 𝓛 (a p.1) p.2) fun p => w826131 𝓛 (a' p.1) p.2) := by
  rw [v301926, ← w661156 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def v788940 : w900195 ℤ (WithTop T) where
  rk _ a t := ⟨v301926 τ 𝓛 φ a t, w725575 τ 𝓛 φ a t⟩
  w106771 _ a := NNReal.eq (v706818 τ 𝓛 φ a)
  w965123 _ b a s t _ h := ⟨v284961 τ 𝓛 φ b a s t h, v323162 τ 𝓛 φ a s t⟩
  w374375 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((w812774 τ 𝓛 φ a a' t 0 t').trans (τ.w622253 φ _ _ _ _)),
      (τ.w524226 φ _ _ _ _ _).trans (w812774 τ 𝓛 φ a a' t w t').ge⟩

theorem w004319 (w940077 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, w098372 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    v301926 τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := w940077.coe_sort
  rw [v301926, ← w661156 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => w053628 (hl p.1) p.2)

end w357961.w258630
