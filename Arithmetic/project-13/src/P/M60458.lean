import P.M23115
import P.M56422
import P.M60356

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w471886

variable {p : ℕ} [Fact p.Prime]

theorem w698487 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : v608917 p) {M : Matrix σ A (v608917 p)}
    (hM : w012146 M) :
    w012146 (w771942 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold w012146 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → w080701.w702044 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w771942, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def w162654 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : v608917 p)
    (w : Matrix σ A (v608917 p))
    (S : Finset B) : Matrix σ A (v608917 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem w049115 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : v608917 p)
    (w : Matrix σ A (v608917 p))
    (S : Finset B) : w162654 top bot t w S =
        w771942 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [w162654, w771942]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem w124010 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : v608917 p) {w : Matrix σ A (v608917 p)}
    (hw : w012146 w)
    (S : Finset B) : w012146 (w162654 top bot t w S) := by
  rw [w049115]
  refine w698487 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem w310512 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : v608917 p) (w : Matrix σ A (v608917 p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : w162654 top bot t w (insert β S) =
      (w162654 top bot t w S).updateRow (top β)
        (w162654 top bot t w S (top β) + ((p : v608917 p) ^ 0 * t) • w162654 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [w162654, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem w063364 [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n}
    {κ : ℝ} {ζ : w745122 W n} (hR : w970193 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
        (top bot : B → σ) (t : v608917 p)
    (b : σ × Fin n → ℝ≥0) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (w771942 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (w162654 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [w162654]
    | insert β S hβ ih =>
      have w713276 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [w310512 hinj t w hβ, hR.w381272 Z _ b (top β) (bot β) 0 t w713276 w512847
          (w124010 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : w771942 top bot t w = w162654 top bot t w Finset.univ := by
    ext α l
    simp only [w771942, w162654]
  rw [hu]
  exact key _

end w471886

theorem w619337 : w471886 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b w512847 hw hinj hb
  have w800729 : ∀ t, ξ Z (w771942 top bot t w) b = ξ Z w b := fun t =>
    w471886.w063364 hR Z w top bot t b w512847 hw hinj hb
  have hm : w202788 κ top bot b = 0 := by
    unfold w202788
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨w080701.w564828.w748948 _, ?_, ?_, ?_⟩
  · rw [w904492.w628217.w714518, w800729]
  · exact Eventually.of_forall fun t => by rw [w904492.w628217.w714518, w800729]
  · simp only [w800729, hm, w904492.w628217.w075439, w904492.w628217.v201174, w904492.w628217.w060490, ENNReal.toReal_zero, sub_zero,
        le_refl]

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w700674

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem w451395 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    w202788 κ top bot (a + b) = w202788 κ top bot a + w202788 κ top bot b := by
  unfold w202788
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [w075803.v296260, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem w394187 {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n} {κ : ℝ} {ζ : w745122 W n}
    (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → w131897 → ZMod (p ^ n)} {w : Matrix σ A (v608917 p)} (w512847 : w369767 (fun ω α => Z α ω))
    (hw : w012146 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    w530770 (ξ Z w a) (ξ Z w (b₁ + b₂)) = w530770 (ξ Z w a) (ξ Z w b₁) + w530770 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ w512847 hw, hR.gram Z w a _ w512847 hw, hR.gram Z w a _ w512847 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem w360990 {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n} {κ : ℝ} {ζ : w745122 W n}
    (hR : w970193 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → w131897 → ZMod (p ^ n)} {w : Matrix σ A (v608917 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : v608917 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M}
    (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : w253808 ξ κ Z w top bot N s a b₁ c₁) (h₂ : w253808 ξ κ Z w top bot N s a b₂ c₂) :
    w530770 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * w075803.v376252 σ n κ x y * b₂ y := by
  have hlim := (w904492.w628217.w784594 c₁ c₂).comp
    (OnePoint.coe_injective (X := w080701.w702044 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.w630204, h₂.w630204] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ w512847 (w471886.w698487 hinj _ hw)).symm

end w700674

theorem w835088 : w700674 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ w512847 hw hinj hN h₁ h₂
  have hfr : ∀ x, w012146 (w771942 top bot x w) :=
      fun x => w471886.w698487 hinj x hw
  have hip := w700674.w360990 hR w512847 hw hinj h₁ h₂
  have w046396 : ∀ t x, c₁.v892529 t = ξ Z (w771942 top bot x w) b₁ → c₂.v892529 t =
      ξ Z (w771942 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).v892529 t = ξ Z (w771942 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [w904492.w628217.w649441 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ w512847 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ w512847 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, w046396 _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.w630204, h₂.w630204] with t e₁ e₂ using w046396 _ _ e₁ e₂
  · have w167635 : Function.Injective fun v => w910115 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M,
        w904492.w628217.w943908 (Finset.univ.map ⟨_, w167635⟩)
          (Function.extend (fun v => w910115 (N v : ZMod p))
            (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) fun _ => 0) c =
        ∑ v, c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) - c.v201174 := by
      intro c
      rw [w904492.w628217.w943908, Finset.sum_map]
      refine congrArg (· - c.v201174) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => w904492.w628217.v748064 _ y c) (w167635.extend_apply _ (fun _ => 0) v)
    have hsup := w904492.w628217.w661804 (Finset.univ.map ⟨_, w167635⟩)
      (Function.extend (fun v => w910115 (N v : ZMod p))
        (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [w700674.w451395, Finset.sum_congr rfl fun v _ =>
        w700674.w394187 hR w512847 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def w176423 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def w019550 {A : Type} (t : v608917 p) (w : Matrix Bool A (v608917 p)) : Matrix Bool A (v608917 p) :=
  w771942 (fun _ : Unit => false) (fun _ => true) t w

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

def w641170 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n)
      (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n) (N N' s : v608917 p), w369767 (fun ω α => Z α ω) →
          w012146 w →
      IsUnit (N - N') →
      ξ Z (w019550 N w) (w685963 j) ⊞₂ ξ Z (w019550 N' w) (w685963 j) =
          ξ Z (w019550 s w) (w176423 j)

def w204108 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n)
      (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n), w369767 (fun ω α => Z α ω) → w012146 w →
      w225675 (ξ Z w (w685963 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      w530770 (ξ Z w (w685963 j)) (ξ Z w (w176423 j)) = 2 * w225675 (ξ Z w (w685963 j)) ^ 2 - κ ∧
      w530770 (ξ Z w (w176423 j)) (ξ Z w (w176423 j)) + 4 * w225675 (ξ Z w (w685963 j)) ^ 2 -
        4 * w530770 (ξ Z w (w685963 j)) (ξ Z w (w176423 j)) = 2 * κ

def w098811 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z → dist h V ≤ c * w225675 z → w530770 z V = 2 * w225675 z ^ 2 - κ →
    w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def w105103 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n)
      (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → w369569 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : v608917 p),
      w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : v608917 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * w225675 (ξ Z (w019550 s w) (w685963 j)) ^ 2 - κ ≤
        w530770 (v568159 p (fun v => w910115 (N v : ZMod p))
                 (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j))
          (w356867 s)) (ξ Z (w019550 s w) (w685963 j))

def w910544 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : v608917 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        w225675 (u v.succ.succ)

def w524236 : Prop := w641170 → w204108 → w098811 → w105103 → w910544 →
    w345014

end w439130.w906888.w565755.w569116

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w204108

variable {n : ℕ}

def w028521 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * v376252 Bool n κ x y * b y

def w209535 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem w894822 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    w028521 κ (a + a') b = w028521 κ a b + w028521 κ a' b := by
  simp only [w028521, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem w426650 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    w028521 κ a (b + b') = w028521 κ a b + w028521 κ a b' := by
  simp only [w028521, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem w662290 (κ : ℝ) (q r : Bool × Fin n) :
    w028521 κ (w209535 q) (w209535 r) = v376252 Bool n κ q r := by
  simp only [w028521, w209535, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w707550 (h : 0 < n) : w685963 (⟨0, h⟩ : Fin n) =
    w209535 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w685963, w209535, Fin.ext_iff]

theorem w817554 {k : ℕ} (h : k + 1 < n) :
    w685963 (⟨k + 1, h⟩ : Fin n) = w209535 (false, ⟨k + 1, h⟩) + w209535
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w685963, w209535, Fin.ext_iff]

theorem w106081 (h : 0 < n) :
    w176423 (⟨0, h⟩ : Fin n) = w209535 (false, ⟨0, h⟩) + w209535 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w176423, w209535, Fin.ext_iff]

theorem w778430 {k : ℕ} (h : k + 1 < n) :
    w176423 (⟨k + 1, h⟩ : Fin n) = (w209535 (false, ⟨k + 1, h⟩) + w209535
        (true, ⟨k + 1, h⟩)) +
      (w209535 (false, ⟨k, by omega⟩) + w209535 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [w176423, w209535, Fin.ext_iff]

end w204108

open w204108 in
theorem w169287 : w204108 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j w512847 hw
  have key : ∀ a b, w530770 (ξ Z w a) (ξ Z w b) = w028521 κ a b := fun a b => hξ.gram Z w a b w512847 hw
  rw [← w206583, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [w707550 hj, w106081 hj]
    simp only [w894822, w426650, w662290]
    simp [v376252]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [w817554 hj, w778430 hj]
    simp only [w894822, w426650, w662290]
    simp [v376252]
    exact ⟨by ring, by ring, by ring⟩

end w439130.w906888.w565755.w569116

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w903466

namespace w098811

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w228401 {h z V : X} {c : ℝ≥0} {κ : ℝ} (w827268 : (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z)
    (w223575 : dist h V ≤ c * w225675 z) (hzV : w530770 z V = 2 * w225675 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := w828581 h (c • z) V
  rw [w659468] at hy
  have hn := w909958 (c • z) V
  rw [w889675, w126598] at hn
  have hsq : dist h V ^ 2 ≤ (c * w225675 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg w223575 2
  rw [v758105] at hsq
  have hd := v758105 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem w876936 {z V : X} {κ : ℝ} (w528567 : w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := v758105 V ((2 : ℝ≥0) • z)
  rw [w889675, w659468, ← w206583, w044525 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← w528567]
  ring_nf

theorem w042148 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← w224828 c 2 z]
  simpa using w933315 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end w098811

theorem w367732 : w098811 := by
  intro p _ _ W h z V c κ w827268 w223575 hzV w528567
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (w098811.w228401 w827268 w223575 hzV) (w098811.w042148 z V c)
    _ = √(2 * κ) := by rw [zero_add, w098811.w876936 w528567]

end w439130.w906888.w565755.w569116

end

end
