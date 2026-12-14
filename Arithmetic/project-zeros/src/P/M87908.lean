module
public import P.M25422

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w258630
variable {T : Type} [Preorder T] (τ : w791443 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem w295901 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.w376597 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.w469113 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem w798958 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.w376597 φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.w469113 φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem w964685 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.w376597 φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun w713276 => hk (Matrix.one_apply_ne w713276)
  exact h i

theorem w661156 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (w964685 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := w964685 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def w098372 (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def w826131 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if w098372 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem w053628 {l : T} (h : w098372 𝓛 l) (m : 𝓛) : w826131 𝓛 l m = l := by
  simp [w826131, h]

theorem w474907 {s : WithTop T} (h : ¬ w098372 𝓛 s) (m : 𝓛) : w826131 𝓛 s m = m.1 := by
  simp [w826131, h]

theorem w098372.v178217 {s : WithTop T} (h : w098372 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem w413684 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', w826131 𝓛 s m ≤ w826131 𝓛 s' m' := by
  by_cases hb : w098372 𝓛 s'
  ·
    have ha : w098372 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.v178217
    obtain ⟨y, rfl⟩ := hb.v178217
    exact ⟨m, by rw [w053628 ha, w053628 hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : w098372 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.v178217
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [w053628 ha, w474907 hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (w474907 ha m).trans_le (w474907 hb m).ge⟩

def v301926 (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => w826131 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem w725575 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ v301926 τ 𝓛 φ a t := w798958 τ φ _ _

theorem v706818 (a : κ → WithTop T) : v301926 τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (w725575 τ 𝓛 φ a 0)
  rw [v301926, Matrix.submatrix_zero]
  exact w295901 τ φ _

theorem v323162 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    v301926 τ 𝓛 φ a (s * t) ≤ v301926 τ 𝓛 φ a t := τ.w356993 φ s (t.submatrix id Prod.fst) _

theorem v284961 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : v301926 τ 𝓛 φ a (s * t) ≤ v301926 τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (w413684 hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold v301926
  refine Eq.trans_le ?_ (τ.w376597 φ (s.submatrix id Prod.fst) _ q (fun p => w826131 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (w413684 (h k i hki) m').choose_spec

theorem w812774 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    v301926 τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => w826131 𝓛 (a p.1) p.2) fun p => w826131 𝓛 (a' p.1) p.2) := by
  unfold v301926
  rw [← w661156 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def v788940 : w900195 ℤ (WithTop T) where
  rk _ a t := ⟨v301926 τ 𝓛 φ a t, w725575 τ 𝓛 φ a t⟩
  w106771 _ a := NNReal.eq (v706818 τ 𝓛 φ a)
  w965123 _ b a s t _ h := ⟨v284961 τ 𝓛 φ b a s t h, v323162 τ 𝓛 φ a s t⟩
  w374375 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((w812774 τ 𝓛 φ a a' t 0 t').trans (τ.w622253 φ _ _ _ _)),
      (τ.w524226 φ _ _ _ _ _).trans (w812774 τ 𝓛 φ a a' t w t').ge⟩

theorem w004319 (w940077 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, w098372 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    v301926 τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := w940077.to_subtype
  unfold v301926
  rw [← w661156 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact w053628 (hl p.1) p.2

end w357961.w258630
