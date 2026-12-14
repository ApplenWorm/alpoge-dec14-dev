module
public import P.M53833
import P.M19511

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra w687479 F] [Algebra w687479 Ω] {g : ℕ}

namespace v325557

theorem w925802 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    v489398 L ψ T = ψ • v489398 L 1 T := by
  simp [v489398, smul_smul]

theorem w271209 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    v489398 L (-ψ) T = -v489398 L ψ T := by
  simp [v489398, neg_smul]

theorem w779133 {s : w267866} {w : Valuation Ω ℝ≥0} (h : w399005 s w) : v767183 s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem w152410 (hB : w135282) {K : Type} [Field K] [Algebra w687479 K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent w687479 T) (hψ : ψ ≠ 0) : v489398 w687479 ψ T ≠ 0 := by
  rw [w925802]
  exact smul_ne_zero hψ ((hB w687479 K n T).2.1.1 hT)

theorem w932984 (hB : w135282) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : w012146 w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : v489398 w687479 α V = v489398 w687479 β U ∨ v489398 w687479 α V = -v489398 w687479 β U)
    (hβ : β ≠ 0) (hw : w α = w β) : w012146 w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have w557112 : ∀ φ : Ω, v489398 w687479 φ V = v489398 w687479 (φ * A.det) U := fun φ => (hB w687479 Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, v489398 w687479 ψ U = v489398 w687479 ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB w687479 Ω n U).2.2 hU.basis).1 (v489398 w687479 ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have w107972 : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((w557112 α).symm.trans h)]
    · rw [uniq _ _ (((w557112 α).symm.trans h).trans (w271209 β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have w800877 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, w107972, hw]
  have w953043 : A.det ≠ 0 := fun h₀ => by simp [h₀] at w800877
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have w631487 : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ w953043, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, w800877, inv_one, one_mul]
    exact hadj i j
  have w641463 : ∀ j, KaehlerDifferential.D w687479 Ω (U j) = ∑ k, N j k • KaehlerDifferential.D w687479 Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, w631487]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB w687479 Ω n U).2.2 hU.basis).2.1 V ((hB w687479 Ω n V).2.1.2 ?_)
    rw [w557112 1, one_mul, w925802]
    exact smul_ne_zero w953043 ((hB w687479 Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [w641463, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end v325557

public theorem w954569 (hP : w016076) (a b : F →ₐ[w687479] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : v359387 w687479 x) (h : v489398 w687479 φ x = v489398 w687479 ψ T) (h' : v489398 w687479 φ x = v489398 w687479 ψ' T') :
    w950081 a b φ x = v489398 w687479 (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[w687479] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc w950081 a b φ x = v489398 w687479 (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold w950081
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = v489398 w687479 (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem w411422 : w106176 := by
  intro K w653367 F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ w997474 hw w559697 h₁ h₂
  have weak := v325557.w779133 hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.w151989 F s (w578634 w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.w151989 F s (w578634 w b) g).2 _ _ h₂
  subst v₁ v₂
  have w794167 : w012146 w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (w653367 F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 w559697
  have w016485 : w399005 s (w578634 w c) := hw.v663963 c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, w167902 s (w578634 w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower w687479 F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.w573116 F Φ s w g (g + g) x _ hx w794167.basis (K.w331257 Φ s w _ _ hw w794167)
    exact (K.w151989 F s (w578634 w c) g).1 T' w016485 hT' hG
  obtain ⟨w592235, e₃, -⟩ := ((K.w625828 w687479 F g T₃).2.2 c₃.frame.basis).1 (v489398 w687479 φ x)
  refine ⟨w578634 w c w592235, ⟨w016485, T₃, w592235, c₃.frame, e₃, rfl⟩, ?_⟩
  have w821791 : w950081 a b φ x = v489398 w687479 (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    w954569 K.w918977 a b hx e₁ e₂
  have w119351 : w950081 c b φ x = v489398 w687479 (c w592235 * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    w954569 K.w918977 c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[w687479] Φ} {T : Fin g → F}, w012146 (w578634 w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have w912126 : v489398 w687479 φ x ≠ 0 := v325557.w152410 K.w625828 hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact w912126 (by rw [e₁]; simp [v489398])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact w912126 (by rw [e₂]; simp [v489398])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have w963473 := fun ω t => (K.w151989 Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c w592235 * b ψ₂) := by
    have w535036 : w596148 s w (w950081 a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, w794167, w821791, rfl⟩
    rcases w997474 with h | h
    · exact (w963473 _ _ w535036).2 _ _ (integral c₃.frame) (by rw [← h, w119351])
    · have := (w963473 _ _ w535036).2 _ (-(c w592235 * b ψ₂)) (integral c₃.frame)
        (by rw [v325557.w271209, ← w119351, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have w551420 : w578634 w a ψ₁ ≤ w578634 w c w592235 := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨w551420, fun hf => le_antisymm ?_ w551420, fun heq => ?_⟩
  · have w434451 := (w653367 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have w899990 : w596148 s w (w950081 c b φ x) (w (c w592235 * b ψ₂)) := ⟨hw, _, _, w434451, w119351, rfl⟩
    have le₂ : w (c w592235 * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases w997474 with h | h
      · exact (w963473 _ _ w899990).2 _ _ (integral c₁.frame) (by rw [h, w821791])
      · have := (w963473 _ _ w899990).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, w821791, v325557.w271209])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (w653367 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (v325557.w932984 K.w625828 w794167
      (integral c₃.frame) (by rw [← w821791, ← w119351]; exact w997474)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end w439130.w611278.w561494
