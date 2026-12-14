import P.M72764
import P.M54017
import P.M81211

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

namespace w576900

section w943908
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (v129527 K dep)}

theorem w288042 (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h
theorem w157166 : w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => w294710 h h'
theorem w151550 (h : S ≤ w271546 p dep K ω x) (b : ℕ) : S ^ b ≤ w271546 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans w157166
theorem w748184 (h : S ≤ w360719 p dep K ω x) (b : ℕ) : S ^ b ≤ w360719 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using w034142 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => w262550 h h')

theorem w189907 (e f : ℕ) : (S * w271546 p dep K ω x) ^ e * w271546 p dep K ω y ^ f ≤ S ^ e * w271546 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (w151550 le_rfl e) (w151550 le_rfl f)).trans w157166)

theorem v891008 {E b c : ℕ} (h : S ≤ w271546 p dep K ω y) (h' : S' ≤ w271546 p dep K ω y) (h'' : S'' ≤ w271546 p dep K ω y)
    (z₁ : S ^ E * w271546 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * w271546 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * w271546 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * w271546 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (v129527 K dep)}, T ≤ w271546 p dep K ω y → T * w271546 p dep K ω x ≤ w271546 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans w157166
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (w961454 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((w189907 _ _).trans z₃))
  refine (mul_le_mul' (w961454 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((w189907 _ _).trans z₁) ((w189907 _ _).trans z₂)
end w943908

section w418408
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n}

theorem w170331 (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ w707803 p n k r τ γ U j := rfl
theorem w348914 (j : ℕ) : w707803 p n k r τ γ U j ≤ w271546 p _ _ 1 k := inf_le_left.trans inf_le_left
theorem w467975 (j : ℕ) : null p _ n k r τ γ U j ≤ w271546 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [w170331]; exact sup_le ih (w348914 j)

theorem w366853 (m : ℕ → ℕ) {Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, w707803 p n k r τ γ U j ^ m j *
      w271546 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * w271546 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [w170331]
    refine (mul_le_mul' (w961454 (w467975 i) (w348914 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (w151550 le_rfl _) le_rfl).trans w157166)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (w288042 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (w151550 le_rfl _) le_rfl).trans w157166).trans
        (w288042 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end w418408

section w731238
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def w617383 (w : w689164 (w667447 L V)) : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) dep) :=
  (w465421 p dep N y w).map (w722469 p dep (w080701.w702044 p) N).subtype
variable {p dep N y}
theorem w423702 {w : w689164 (w667447 L V)} {Q : v129527 (w080701.w702044 p) dep} : Q ∈ w617383 p dep N y w ↔
    ∃ h : Q ∈ w722469 p dep (w080701.w702044 p) N, (⟨Q, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w465421 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem w443535 (w w' : w689164 (w667447 L V)) : w617383 p dep N y (w ⊓ w') = w617383 p dep N y w ⊔ w617383 p dep N y w' :=
  Submodule.map_sup _ _ _
theorem w206870 {w : w689164 (w667447 L V)} {l : List (w689164 (w667447 L V))} {Q : v129527 (w080701.w702044 p) dep}
    (h : Q ∈ w617383 p dep N y w) (hl : ∀ x ∈ l, Q ∈ w617383 p dep N y x) : Q ∈ w617383 p dep N y (.v350108 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := w423702.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := w423702.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact w423702.2 ⟨h1, h2, h3⟩
end w731238

section w794256
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w020830 {Q : v129527 (w080701.w702044 p) fun _ : ι => n} {x : ℝ} :
    v602423 (κ := κ) (φ := φ) (s := s) p n Q ∈ w271546 p (w198376 ι κ φ n s) _ 1 x ↔ Q ∈ w271546 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = w198376 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => w606670.2 fun a ha => ?_, fun hQ => w270500.w682818 h (ω := 1) hQ⟩
  have inj : Function.Injective (w482171 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : w534253 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (w482171 (κ := κ) (φ := φ) (s := s) n v).1.2 = (w482171 (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := w606670.1 hQ (Finsupp.mapDomain (w482171 n) a) (by
    rw [v602423, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (w270500.w772912 h 1 a).symm.trans_le this

theorem w838972 {i j : Fin s} (h : j ≤ i) (l : w534253 ι κ φ s) : w502878 (w591434 κ j) l ≤ w502878 (w591434 κ i) l := by
  have sub : l ∈ w591434 (ι := ι) (φ := φ) κ j → l ∈ w591434 (ι := ι) (φ := φ) κ i := by
    simp only [w591434, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem w578334 {N : ℝ} {y : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ} (x : v167553 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : w617383 p (w198376 ι κ φ n s) N y (w120647 κ n x j) ≤ w617383 p (w198376 ι κ φ n s) N y (w489150 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [w489150, dif_pos j.2, w443535]
    exact le_sup_right
  | succ i _ ih =>
    rw [w489150]
    split_ifs
    · rw [w443535]
      exact le_sup_of_le_left ih
    · exact ih
end w794256

end w576900
end w439130.w949381
