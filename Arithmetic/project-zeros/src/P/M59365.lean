module

public import P.M08298
import P.M67128
import P.M70864
import P.M07097
import P.M88122
import P.M99878
import P.M59505
import P.M10674
import P.M28661
import P.M89781
import P.M59184
import P.M70893
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem w623087.v663963 {f : Γ' → Γ} (hf : v527728 f) {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 (v663963 f hf y) (v663963 f hf y') e := by
  intro X hX
  exact h _ (w723595 hf X hX)

theorem w623087.add {y y' z z' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e) (h' : w623087 z z' e') :
    w623087 (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (w357961.w903466.w933315 _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w623087.smul (c : ℝ≥0) {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [w357961.w903466.v039638]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem w623087.w062687 (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 (w062687 ρ φ y) (w062687 ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ≤ e
  refine (w357961.w903466.w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem w623087.push [Nonempty Φ] {y y' : w889322 w (Γ × Φ)} {e : ℝ} (h : w623087 y y' e) : w623087 (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := w357961.w080701.w264918 Φ hX.1
  have hex : ∃ U : w131897 → Φ, w369767 (v908891 X U) := ⟨U, w250976.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (w085893 y X) (w085893 y' X) ≤ e
  simp only [w085893, dif_pos hex]
  exact (w181844.w207485 X _ _).trans (h _ hex.choose_spec)

theorem w623087.w145985 (θ : ℝ≥0) {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 (w145985 θ y) (w145985 θ y') e := by
  intro X hX
  exact (w357961.w080701.w538842 ((y.fix X hX).w982659 hX.1) ((y'.fix X hX).w982659 hX.1) θ).trans (h X hX)

theorem w623087.v815277 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 (v815277 ρ φ ψ y) (v815277 ρ φ ψ y') e :=
  w623087.w145985 ρ (w623087.w062687 ρ ψ (w623087.w062687 ρ φ h))

end One

section w200342

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem w162946 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    v527728 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // w961946 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem w111616 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w961946 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w961946 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem w488762 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : w889322 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : w623087 y y' e) : w623087 (w607383 θ q' y) (w607383 θ q' y') e := by
  intro V hV
  have hu : w369767 fun o => w961946 (V o).1 (V o).2 := hV.comp w162946
  show dist (y.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2)
    (y'.Y (fun o => w961946 (V o).1 (V o).2) ⊞₂ θ • w851296 w.A.tow058570 fun o => (V o).2) ≤ e
  refine (w357961.w903466.w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem w608529 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : w889322 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : w623087 y y' e) : w623087 (w690944 ρ q' y) (w690944 ρ q' y') e := by
  intro V hV
  have hu : w369767 fun o => w961946 (V o).2 (V o).1 := hV.comp w111616
  show dist (y.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2)
    (y'.Y (fun o => w961946 (V o).2 (V o).1) ⊞₂ ρ • w851296 w.A.tow058570 fun o => (V o).2) ≤ e
  refine (w357961.w903466.w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem w623087.w792382 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : w889322 w (∀ α, ZMod (q α))} {e : ℝ}
    (h : w623087 y y' e) : w623087 (w792382 θ q' y) (w792382 θ q' y') e :=
  w623087.push (w623087.v815277 2 Prod.fst Prod.snd (w488762 θ q' h))

theorem w623087.v243971 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : w889322 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : w623087 y y' e) : w623087 (v243971 ρ q' y) (v243971 ρ q' y') e :=
  w623087.push (w608529 ρ q' h)

end w200342

section w569116

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem w082722 (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (w904492.w381057 R (t • y)) (w904492.w381057 R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w316332 : ∀ u : w.A.M.F, dist (u.v311397 (R : ℝ≥0)) (w904492.w381057 R u) ≤ 1 := by
    intro u
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (u.v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).v311397 (R : ℝ≥0)) ((t • y').v311397 (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [w357961.w903466.v039638] at h
    exact h
  have h4 := dist_triangle4 (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0)) ((t • y').v311397 (R : ℝ≥0))
    (w904492.w381057 R (t • y'))
  linarith [dist_comm (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0)), w316332 (t • y), w316332 (t • y')]

theorem w623087.w482450 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → w889322 w Γ} {e : ℝ} (h : ∀ v, w623087 (z v) (z' v) e) :
    w623087 (w482450 hν pt t R z) (w482450 hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  have w833458 : ∀ v, dist (w904492.w381057 R (t • (z v).Y X)) (w904492.w381057 R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (w082722 _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := w167635
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = w143472 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = w143472 hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have w201816 : ∀ v, D.z v = w904492.w381057 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have w737349 : ∀ v, D'.z v = w904492.w381057 R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have w110546 := w904492.w477901 D D' hgg _ w190203
  have w469865 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [w201816, w737349]; exact w833458 v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w999239 := w560912.w473092 hm (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (w594299 : Fin k → w889322 w Γ) (w218667 : w904492.v999155 w.A.M k), w218667 = w143472 hν t R w594299 X →
      (v477383.w482450 hν pt t R w594299).Y X = ((k : ℝ≥0) * t)⁻¹ • (w218667.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 := by
    intro w594299 w218667 hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', w357961.w903466.v039638]
  have w577141 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [w577141]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (w999239.trans (w110546.trans w469865)) (inv_nonneg.mpr w666504.le)
    _ = e + 2 / t := h5

end w569116

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem w623087.v361912 {F F' : ∀ α, w889322 w (Γ α)} {e : σ → ℝ} (h : ∀ α, w623087 (F α) (F' α) (e α)) :
    w623087 (w889322.v361912 F) (w889322.v361912 F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have w327966 : (∀ α, w369767 fun o => X o α) ∧ w380137 fun α o => X o α :=
    (w834876 (E := fun α o => X o α)).mp hX
  have hsq := w883580.w780726 w.A w327966.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (w327966.1 α), (F α).mean _ (w327966.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (w327966.1 α), (F' α).mean _ (w327966.1 α)⟩)
  show dist (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
    (w381257 Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
        (w381257 Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
          (w381257 Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (w327966.1 α)) 2)

end Pi

end v477383

end w920300
