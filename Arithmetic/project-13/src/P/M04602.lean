import P.M89658
import P.M38946
import P.M65945
import P.M88122
import P.M10674

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w395727)

private theorem w472989 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (v608917 p)) (c : σ → v608917 p) (hc : ∀ α, IsUnit (c α)) :
    w012146 (Matrix.of fun α l => c α * w α l) ↔ w012146 w := by
  let v : σ → (w080701.w702044 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold w012146
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold w012146
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem w691753 (w : σ → 𝒜 → A.v129527) (u : σ → A.v129527)
    (hu : ∀ α, IsUnit (P.2 (u α))) : w999350 P (w155615 u w) ↔ w999350 P w := by
  have h := w472989 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [w999350, w155615, map_mul] using h

omit [DecidableEq σ] in
private theorem w283211 (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (u : σ → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.w557519 P Z (w155615 u w) a y e p ↔ S.w557519 P Z w a y e p := by
  have w167635 : w999350 P w → ∀ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) Z E p →
      S.v749107 (w155615 u w) a P E = S.v749107 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).w515110.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [v501792.v749107, w155615, map_mul] using h
  rw [v501792.w557519, v501792.w557519, w691753 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← w167635 hw E hE]
    exact h E hE
  · rw [w167635 hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem w802309 (w : σ → 𝒜 → A.v129527) (c : A.v129527) (α γ β : σ) (l : 𝒜) :
    (P.2 (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [w025540, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem w880839 [Finite σ] (w : σ → 𝒜 → A.v129527) (c : A.v129527) {α γ : σ} (hαγ : α ≠ γ)
    (hw : w999350 P w) : w999350 P (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [w999350, w012146, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, w802309,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem w271773 (hPK : w289083) (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.w557519 P Z w a y e p) :
    S.w557519 P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem w353415 (hPK : w289083) (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.v129527) {α γ : σ} (hαγ : α ≠ γ)
    (w378092 : ∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l)
    (h : S.w557519 P Z w a y e p) :
    S.w557519 P Z (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨w880839 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).w381272 _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr w378092]
  exact h E hE

theorem w385397 : w208988 := by
  intro hPK w209468 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => w283211 S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ w695666 hM w344452 h
  have w606045 : IsUnit ((N : v608917 P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact w344452
  have hN : IsUnit (P.2 (-(N : A.v129527))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left w606045).neg
  have w573381 : IsUnit (P.2 (v : A.v129527)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right w606045
  have w378092 : ∀ l, w499190 (fun j => w308158 (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      w499190 (fun j => w308158 (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (w209468 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 w695666) h2
    · exact zero_le
    · exact le_rfl
  have h2 := w271773 S P hPK hP Z _ _ y e p α γ h
  have h3 := (w283211 S P hP Z _ (Function.update 1 α (-(N : A.v129527)))
    (w308158 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := w353415 S P hPK hP Z _ _ y e p 1 hαγ w378092 h3
  have h5 := (w283211 S P hP Z _ (Function.update 1 γ (v : A.v129527))
    (w308158 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using w573381
      · simp [hβ]).2 h4
  convert h5 using 2
  have w487710 : ((M : ℤ) : A.v129527) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [w025540, w155615, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases w223819 : β = γ
    · subst w223819
      simp [hαγ, hβα, Equiv.swap_apply_right, w487710]
      ring
    · simp [hβα, w223819, Ne.symm hβα, Ne.symm w223819, Equiv.swap_apply_of_ne_of_ne hβα w223819]

end w439130.w906888.w682013.v992012

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w171898

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem v208067 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem w330682 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem w069986 (F : 𝒜' → 𝒜 → ℤ) : w446596 fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [v208067]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := v208067 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, w330682, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem w023412 (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' w573381
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [w573381 (.inr b) (by simp)]
  | inr b => rfl

private theorem w292238 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem w762616 {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (w573381 : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have w220495 : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using w573381 (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => w220495 b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem w451665 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, v489398 w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    w673423 (fun v => v + shift F v) (w286084 w w')
      (w025540 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (w286084 w w')) := by
  refine ⟨w069986 F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [v489398, w025540, Fintype.sum_sum_type, w286084, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [v489398, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [v489398, w025540, Fintype.sum_sum_type, w286084, shift]

private theorem w026457 {A : v166225} {n : ℕ} {L : w140411 A n} (hL : L.v502187) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, w237831, w300820, w464893, -, -⟩ := hL.w987722
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w982076 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.w794754 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) w464893])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) := by
          gcongr
      _ ≤ L.π := w300820
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end w171898

open w171898 in
theorem w823750 : w238888 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z w512847
  obtain ⟨w374197, w245266⟩ := w026457 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans w374197
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ w245266
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : w354531, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, w932892 (w060389 g Z) (v987712 φ Z) L.π ∧
      w673423 φ (w286084 w w')
        (w025540 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.v129527)) (w286084 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F w948087 w168374 using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x w512847).2 (Set.range Sum.inl) (shift F)
        (w023412 F) (w292238 F) (w762616 F w948087 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, w451665 w w' top bot _ F w168374⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560

namespace w479627
variable {A : v166225} {n : ℕ} {L : w140411 A n}
theorem w849280 (h : L.v502187) : L.U ^ 13 * L.ρ ≤ L.S.w392597 ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.w806956 ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * w023137 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * w445411 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.w630835 / 2 := by
  have un := w638772.w849280 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, w955980⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, w894435, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, w806956, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have w383021 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ w383021 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ w383021
  have w585370 : 1 ≤ L.J := x1.trans w955980
  have w455129 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have w510753 : L.U ^ 13 * L.ρ ≤ L.S.w392597 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨w510753, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w383021 (by norm_num))
      (h0.trans hT)) w806956, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans w585370) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ w585370 two_ne_zero) (zero_le_one.trans (one 15))]
  · have w308122 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.w392597 := by exact_mod_cast w510753
    have w641148 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) w455129
    have w288486 : (1 : ℝ) ≤ L.ρ := w641148.trans (Nat.le_ceil _)
    have w468430 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have w588463 : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
    have c0 := L.S.w727006.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.w392597) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) w308122 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) w588463]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans w588463) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have w513829 : L.J ≤ L.h := by
      rw [w140411.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ w383021 (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ w455129 two_ne_zero)) (by linarith)
    have err : w023137 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [w023137]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * w445411 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w468430 (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [w140411.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [w140411.w630835]; ring)
end w479627

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560

theorem w323194 : w767825 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu w305471 close w681197
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have w575353 : 0 ≤ r := hr ▸ w603083 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.v132842 q).b (t • x) n = t * (A.v132842 q).b x n :=
      fun t x n => by
    rw [← (A.v132842 q).w110835 t 0, w560912.w352774]
  have w994276 : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.v132842 q).b x ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) - (A.v132842 q).b x' ((A.v132842 q).v885041 ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.v132842 q).w453492 x x').2.2.2.2 _ v887503.o
        ((A.v132842 q).w453492 ((m : ℝ≥0) • y) x).2.1 (A.v132842 q).w464316
    rw [(A.v132842 q).w206923, (A.v132842 q).w206923, sub_zero, sub_zero, (A.v132842 q).w128974, w560912.w500733, w889675,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((w560912.w473092 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.v132842 q).b (u i) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) := fun i => by
    have norm : w225675 (g i • y).w219048 = r := by
      rw [← hr, ← (A.v132842 q).w128974, ← (A.v132842 q).w128974, show (A.v132842 q).v885041 (g i • y) =
          g i • (A.v132842 q).v885041 y from
        (A.w504797 q (g i) y y v887503.o).1, ← _root_.dist_smul (g i) ((A.v132842 q).v885041 y),
            (A.w713460 q (g i) v887503.o).2]
    have own := ((A.v132842 q).w429547 (g i • y) ((m : ℝ≥0) • g i • y)).1
    have w043798 := (abs_le.1 (E.v307400.w569390 (A.v132842 q) (g i • y) ((A.v132842 q).v885041 ((m : ℝ≥0) • y))
      ((A.v132842 q).v885041 ((m : ℝ≥0) • g i • y)))).1
    rw [w560912.w500733, w659468, w206583, norm, NNReal.coe_natCast] at own
    rw [norm] at w043798
    have low : m * (r ^ 2 - δ * r) ≤ (A.v132842 q).b (g i • y) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (w305471 i) w575353]
    have := (abs_le.1 (w994276 _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have w351979 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at w351979
  have fibre := (abs_le.1 (w994276 _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.v132842 q).b h ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) - ∑ i,
      (A.v132842 q).b (u i) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left w681197 (∑ i, c i).coe_nonneg]
  simp only [v166225.w781854, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end w439130.w906888.w682013.v992012

end

end
