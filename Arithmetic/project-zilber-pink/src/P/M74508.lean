import P.M18246
import P.M57549

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w442963
open Matrix MvPowerSeries w380013 w380013.w559729 w380013.w442963
open W (w134706)
open W.w249835 (mono v665726 v122109 mul w524161 v227210 v957874 w579332 v918387)
open w399838 (A w524132)
open w399838.w814828 (w917740 w284459 w813388 v952775 w098041 n746359 w069397)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def w490573 : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def w198964 : ℕ := Fintype.card (Option α) * (w490573 ρ (Option α) β + Fintype.card (Option α))
theorem w893379 : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, w630828 B (M i j)) → (∀ i j, w630828 B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, w134706 (w490573 ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [w490573]
  set r := Fintype.card ρ with hr
  intro B M M' w971503 h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', w761428, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := w579332 β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, w761428, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, w134706 (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v w573381 => by
    induction w573381 using Submodule.span_induction with
    | mem v w573381 => exact h v w573381
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => v665726⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, w573381, e⟩ := row i
    have := v957874 (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (w573381.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have w575353 : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w971503 w575353, mul_le_mul_of_nonneg_left w971503 (mul_nonneg w575353 w575353)]
  · obtain ⟨v, w573381, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, w573381.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, w143137, w864767⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine w143137 (sp S _ (fun v w573381 => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, w573381, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact w864767.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem w771337 : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, w630828 B (M i j)) → (∀ i j, w630828 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, w630828 (w198964 ρ α β * B) (x i) := by
  have h := w893379 ρ (Option α) β
  rw [w198964]
  generalize w490573 ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x w971503 a b c i
  obtain ⟨L, l1, w079641⟩ := h B M M' w971503 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := v918387 (j := none) (w579332 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((w079641 _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine w831427 ⟨_, v0, v2 none, (c v).1 ((w079641 v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have w575353 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left w971503 (mul_nonneg w575353 w575353)]
variable {ρ α β}
theorem w901409 {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : w490573 ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [w490573, Fintype.card_prod]
  nlinarith
end
theorem w456981 (s : w681938) {d R : ℕ} (b : w524132 R) (n : s.s.N ≤ R) (l : d ≤ R) :
    w490573 (w379601 s d) (Fin s.s.N) (Fin d × v593690 d) ≤ A 1 R ∧ w198964 (w379601 s d ⊕ w379601 s d) (Fin s.s.N) (Fin d × v593690 d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, w080042⟩ := n746359 b
  have c1 : Fintype.card (v593690 d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using w098041 b (by omega) (by omega))
  have n1 := (v952775 b le_rfl (show 10 ≤ R ^ 3 by have := w069397 b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans w080042)
  clear w080042
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (w379601 s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have w915672 : Fintype.card (Fin d × v593690 d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have w905775 : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have w383179 := w901409 ((Fintype.card_sum (α := w379601 s d) (β := w379601 s d)).trans_le (by omega)) w905775 w915672
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((w901409 c2 (by rw [Fintype.card_option] at w905775; omega) w915672).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul w905775 (Nat.add_le_add w383179 w905775)).trans (by ring_nf; omega)).trans n1⟩
theorem w160021 : w399838.w814828.w915926 := fun s R b w942729 hs => by
  have hc := fun d => w917740 s d R b w942729
  have hK := fun d => w893379 (w379601 s d) (Fin s.s.N) (Fin d × v593690 d)
  have hK' := fun d => w771337 (w379601 s d ⊕ w379601 s d) (Fin s.s.N) (Fin d × v593690 d)
  refine ⟨A 3 R, w813388 R (by omega), fun X Λ q W Z w468464 hq hW w512847 h0 inj f hW' => ?_⟩
  have n1 := w456981 s b w942729.1 (d := v231836 s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans w942729.1)
  have w570428 : 2 * A 1 R ≤ A 3 R := (w284459 1 R).trans (w813388 R (by omega))
  have w778853 : 1 ≤ X := by linarith
  have w236842 : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [w857491 w468464 k (A 1 R), pow_le_pow_right₀ w778853 h]
  have t1 := fun a c => w784017 (a := a) (c := c) hq hW (w255619 w512847) f
  have t2 := fun b => w141844 (b := b) rfl w512847 inj fun i => (h0 i).2
  obtain ⟨w247127, w187560⟩ := hc _ X W w468464 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, w079641⟩ := hK _ _ _ _ (one_le_pow₀ w778853) w247127 w187560
    refine ⟨L, fun i j => w251762 (mono (l1 i j) (w236842 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← w079641, ← w062619, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (w869001 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨w617143, w020316⟩ := hc _ X Z w468464 hZ'
  have q0 : w630828 (X ^ A 1 R) 0 := w251762 v665726 (by positivity)
  refine w831427 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ w778853) ?_ ?_ (fun u => ?_) i) (w236842 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w247127 _ _, q0, q0, w617143 _ _]
  · rintro (r | r) a
    exacts [w187560 _ _, w020316 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← w062619]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => w018069 rfl w512847 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (w869001 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end w581521.w438664.w442963
