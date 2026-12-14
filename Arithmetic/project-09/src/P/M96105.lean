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
    (h : w315550 s I E j r i ω = w315550 s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [w315550, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, w731238.w899790 ho.2⟩

theorem w465600 (r : ρ) (i : κ) (ω : w731238 I j) : w158275 s I E j (w315550 s I E j r i ω) = s.v r i := by
  rw [w158275, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (w350235 e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (w350235 e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (w350235 e).1.symm
  · simp

theorem w049097 {z : w992292 E → w152394 ρ κ I j} (h : w158275 s I E j z ≠ 0) :
    ∃ r i ω, z = w315550 s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem w803512 : Integral (w158275 s I E j) := fun z => by
  rcases eq_or_ne (w158275 s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := w049097 h
    exact ⟨s.v r i, w465600 r i ω⟩

def v498322 (r : ρ) (i : κ) : w992292 E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem w773869 (r : ρ) (i : κ) (ω : w731238 I j) (v : w992292 E) :
    (w315550 s I E j r i ω v).1 = v498322 r i v := by
  rcases v with (_ | _) | _ <;> rfl

def v493246 (s : w911996 w656522 ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → w731238 I j) (v : w992292 E)
    (k : Fin n) : w152394 ρ κ I j :=
  w315550 s I E j (r k) (i k) (ω k) v

structure w307725 (s : w911996 w656522 ρ κ) (τ : w992292 E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, w361913 (fun a => a) (fun k => v498322 (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem w615778 (ω : Fin n → w731238 I j) (v : w992292 E) :
    w361913 (fun a => a.1) (v493246 s E r i ω v) = w361913 (fun a => a) fun k => v498322 (r k) (i k) v :=
  funext fun _ => w727789 fun k => by rw [v493246, w773869]

theorem w307725.w324283 (h : w307725 s τ r i) (ω : Fin n → w731238 I j) :
    w136502 s I E j n τ (v493246 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [w136502, w073928 _ _ fun v => (w615778 ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => w465600 (r k) (i k) (ω k)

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

theorem w938671 : Integral (w136502 s I E j n τ) := fun z => by
  rcases eq_or_ne (w136502 s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := w401990 h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.w324283, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem w307725.v345744 (h : w307725 s τ r i) : w361913 (fun a => a) i = w297801 τ := by
  funext c
  rw [w297801, ← h.type]
  exact w727789 fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem w307725.row (h : w307725 s τ r i) : w361913 (fun a => a) r = w110606 τ := by
  funext c
  rw [w110606, ← h.type]
  exact w727789 fun _ => Sum.inr_injective.eq_iff.symm

end w357961.v174784.w693706
