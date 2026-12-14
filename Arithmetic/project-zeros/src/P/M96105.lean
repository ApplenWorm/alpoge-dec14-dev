module

public import P.M66848
public import P.M43243

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem w350235 {r r' : ρ} {i i' : κ} {ω ω' : w731238 I j}
    (h : w315550 s I E j r i ω = w315550 s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [w315550, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, w731238.w899790 h0.2⟩

theorem w465600 (r : ρ) (i : κ) (ω : w731238 I j) :
    w158275 s I E j (w315550 s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', w315550 s I E j r i ω = w315550 s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨w350235, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [w158275, key, ite_and]

theorem w049097 {z : w992292 E → w152394 ρ κ I j} (h : w158275 s I E j z ≠ 0) :
    ∃ r i ω, z = w315550 s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem w803512 : Integral (w158275 s I E j) := by
  intro z
  by_cases h : w158275 s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := w049097 h
  exact ⟨_, w465600 r i ω⟩

def v498322 (r : ρ) (i : κ) : w992292 E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def v493246 (s : w911996 w656522 ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → w731238 I j)
    (v : w992292 E) (k : Fin n) : w152394 ρ κ I j :=
  w315550 s I E j (r k) (i k) (ω k) v

structure w307725 (s : w911996 w656522 ρ κ) (τ : w992292 E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, w361913 (fun a => a) (fun k => v498322 (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem w615778 (ω : Fin n → w731238 I j) (v : w992292 E) :
    w361913 (fun a => a.1) (v493246 s E r i ω v) = w361913 (fun a => a) fun k => v498322 (r k) (i k) v := by
  funext l
  exact w727789 fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem w307725.w324283 (h : w307725 s τ r i) (ω : Fin n → w731238 I j) :
    w136502 s I E j n τ (v493246 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (w073928 _ _ fun v => (w615778 ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => w465600 _ _ _)

theorem w307725.w997894 (h : w307725 s τ r i) (ω : Fin n → w731238 I j) :
    w136502 s I E j n τ (v493246 s E r i ω) ≠ 0 := by
  rw [h.w324283]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem w401990 {z : w992292 E → Fin n → w152394 ρ κ I j} (h : w136502 s I E j n τ z ≠ 0) :
    ∃ r i ω, w307725 s τ r i ∧ z = v493246 s E r i ω := by
  choose r i ω hz w573381 using fun k =>
    w049097 (prod_ne_zero_iff.1 (w680411 h) k (mem_univ k))
  obtain rfl : z = v493246 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (w615778 ω v).symm.trans (w906849 h v), w573381⟩, rfl⟩

theorem w561592 (h : w136502 s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → w731238 I j), w307725 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := w401990 hz
  exact ⟨r, i, ω, ho⟩

theorem w938671 : Integral (w136502 s I E j n τ) := by
  intro z
  by_cases h : w136502 s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := w401990 h
  exact ⟨_, (ho.w324283 ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem w307725.v345744 (h : w307725 s τ r i) : w361913 (fun a => a) i = w297801 τ := by
  funext l
  exact (w727789 fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem w307725.row (h : w307725 s τ r i) : w361913 (fun a => a) r = w110606 τ := by
  funext l
  exact (w727789 fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end w357961.v174784.w693706
