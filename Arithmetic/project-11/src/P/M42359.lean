import P.M33131
import P.M65920
import P.M81211

section

noncomputable section
namespace w403962.v823908
open scoped NNReal BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (v129527 K dep)}
theorem w804917 (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w734407 : w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => w294710 h h'

theorem w438991 (h : S ≤ w271546 p dep K ω x) (b : ℕ) : S ^ b ≤ w271546 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans w734407

theorem w243305 (h : S ≤ w360719 p dep K ω x) (b : ℕ) : S ^ b ≤ w360719 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using w034142 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => w262550 h h')

theorem w151299 (e f : ℕ) : (S * w271546 p dep K ω x) ^ e * w271546 p dep K ω y ^ f ≤
    S ^ e * w271546 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (w438991 le_rfl e) (w438991 le_rfl f)).trans w734407)

theorem w579413 {E b c : ℕ} (h : S ≤ w271546 p dep K ω y) (h' : S' ≤ w271546 p dep K ω y)
    (h'' : S'' ≤ w271546 p dep K ω y)
    (z₁ : S ^ E * w271546 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * w271546 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * w271546 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * w271546 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (v129527 K dep)}, T ≤ w271546 p dep K ω y →
      T * w271546 p dep K ω x ≤ w271546 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans w734407
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (w582573 (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((w151299 _ _).trans z₃))
  refine (mul_le_mul' (w582573 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((w151299 _ _).trans z₁) ((w151299 _ _).trans z₂)

end Degree
section w096866
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n}
theorem w170331 (j : ℕ) :
    w439130.null p _ n k r τ γ U (j + 1) = w439130.null p _ n k r τ γ U j ⊔
    w658734 p n k r τ γ U j :=
  rfl

theorem w155474 (j : ℕ) : w658734 p n k r τ γ U j ≤ w271546 p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem w481511 (j : ℕ) : w439130.null p _ n k r τ γ U j ≤ w271546 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (w170331 j).le.trans (sup_le ih (w155474 j))

theorem w362186 (m : ℕ → ℕ)
    {Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, w658734 p n k r τ γ U j ^ m j *
      w271546 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    w439130.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * w271546 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [w170331]
    refine (mul_le_mul' (w582573 (w481511 i) (w155474 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k ^ e *
        w271546 p _ _ 1 z ≤ w271546 p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (w438991 le_rfl e) le_rfl).trans w734407
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (w804917 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (w804917 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end w096866
section w731238
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def w217893 (w : w689164 (w439130.w667447 L V)) : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) dep) :=
  (w439130.w949381.w465421 p dep N y w).map (w722469 p dep (w080701.w702044 p) N).subtype

variable {p dep N y}
theorem w853577 {w : w689164 (w439130.w667447 L V)} {Q : v129527 (w080701.w702044 p) dep} : Q ∈
    w217893 p dep N y w ↔
    ∃ h : Q ∈ w722469 p dep (w080701.w702044 p) N, (⟨Q, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈
        w439130.w949381.w465421 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem w201616 (w w' : w689164 (w439130.w667447 L V)) : w217893 p dep N y (w ⊓ w') =
    w217893 p dep N y w ⊔ w217893 p dep N y w' :=
  Submodule.map_sup _ _ _

theorem w647864 {w : w689164 (w439130.w667447 L V)} {l : List (w689164 (w439130.w667447 L V))}
    {Q : v129527 (w080701.w702044 p) dep}
    (h : Q ∈ w217893 p dep N y w) (hl : ∀ x ∈ l, Q ∈ w217893 p dep N y x) : Q ∈
        w217893 p dep N y (.v350108 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := w853577.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := w853577.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact w853577.2 ⟨h₁, h₂, h₃⟩

end w731238
end w403962.v823908
