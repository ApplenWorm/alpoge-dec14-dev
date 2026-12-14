module

public import P.M85615

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w128345
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def w115841 (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def w723585 {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  w264436 (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem w138403 (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : w723585 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  w492503 B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem w211269 (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, w723585 B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, w857491 n (w264436 (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := w321852 h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => w321852 (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem w553673 (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    w857491 n (w264436 (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = w115841 a w x :=
  prod_congr rfl fun k _ => w492503 a (w k) fun s => x s k

omit [Nonempty P] in
theorem w074537 {Q : Type} (F : v412880 Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (w156992 (B w) p) ≤ s) (h0 : w723585 B ≠ 0) :
    F.val (w156992 (w723585 B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [w723585, w264436, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.v479103 _).trans (hB w hw))])
  have hr : v949032 (w723585 B) (w264436 B) :=
    v949032.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.v163401 hr p).trans ((F.w044907 _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def w623087 (F : Flat) (p : P → v297605) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (w156992 B p) ≤ s)

theorem w643517 {F : Flat} {p : P → v297605} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, w623087 F p (w115841 a w) (B w) N E s) :
    w623087 F p (w857491 n (w264436 (X := fun _ => X) a)) (w723585 B) N E
      (s + Flat.w844658 p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.w264436 (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases w211269 z with ⟨w, x, rfl⟩ | h0
    · rw [w138403]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases w211269 z with ⟨w, x, rfl⟩ | h0
    · rw [w553673, w138403]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.w385255 p]; exact w074537 F.tov412880 B p (fun w => (h w).2.2.2) h0

theorem w272978 {F : Flat} (hF : F.w735106) (p : P → v297605) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (w752278 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, w623087 F p (w115841 a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (w245098 : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(w115841 a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.w684939 (w156992 (w264436 (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.w844658 p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using w752278
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => w723585 (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := w643517 (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (w156992 (w723585 (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases w211269 z with ⟨w, x, rfl⟩ | h0
    · simp only [w156992, w553673]; exact w245098 m hm w x
    · simp only [w156992, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end w357961.v174784.w128345
