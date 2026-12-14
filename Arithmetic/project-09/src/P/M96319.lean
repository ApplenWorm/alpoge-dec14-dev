module

public import P.M85615

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w128345
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def w115841 (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def w723585 {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  w264436 (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem w138403 (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    w723585 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  w492503 (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem w211269 (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, w723585 B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, w857491 n (w264436 (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := w321852 h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => w321852 (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem w553673 (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    w857491 n (w264436 (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = w115841 a w x :=
  prod_congr rfl fun k _ => w492503 (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem w074537 {Q : Type} (F : v412880 Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (w156992 (B w) p) ≤ s) (h0 : w723585 B ≠ 0) :
    F.val (w156992 (w723585 B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.v479103 _).trans (hB w hw))
    exact h0 (funext fun z => by simp [w723585, w264436])
  have h := F.w044907 (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.v163401 (v949032.sub' (S := w723585 B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def w623087 (F : Flat) (p : P → v297605) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (w156992 B p) ≤ s)

theorem w643517 {F : Flat} {p : P → v297605} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, w623087 F p (w115841 a w) (B w) N E s) :
    w623087 F p (w857491 n (w264436 (X := fun _ => X) a)) (w723585 B) N E
      (s + Flat.w844658 p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.w264436 (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := w211269 z
    · rw [w138403]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := w211269 z
    · rw [w138403, w553673]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.w385255]
    exact w074537 F.tov412880 B p (fun w => (h w).2.2.2) h0

theorem w272978 {F : Flat} (hF : F.w735106) (p : P → v297605) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (w752278 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, w623087 F p (w115841 a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (w245098 : ∀ n > 0, ∀ (w : Fin n → ι) z, |(w115841 a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.w684939 (w156992 (w264436 (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.w844658 p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using w752278 n hn
  refine ⟨b n, fun ℓ => w723585 (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := w643517 (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (w156992 (w723585 (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := w211269 (X := X) (ι := ι) z
    · exact (w553673 a w x).symm ▸ w245098 n hn w x
    · rw [show w857491 n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end w357961.v174784.w128345
