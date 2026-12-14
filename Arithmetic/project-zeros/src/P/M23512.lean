module
public import P.M97063
public import P.M89238
import P.M35296
import P.M53546

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w521115
open v556251 v747052.Sub

variable {T : v556251} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem w217317 : T.o ∈ T.C Unit := v556251.w972527 T.o ▸ v556251.w909028

omit [Fintype ρ] in
theorem w191138 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : w803745 v) : w446596 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem w762394 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.w857491 t (U.v345744 v) = (T.w857491 t U).v345744 v :=
  v556251.w956639 t (Matrix.of fun i _ => v i) hU

theorem w081381 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.v609327 S ≤ T.v609327 S' :=
  v556251.w309285 hS (v556251.w253585 hS' ho).1 (le.trans (v556251.w253585 hS' ho).2.1)

theorem w031376 (h : T.v229830 S) : T.v609327 S = S :=
  le_antisymm (v556251.w309285 h.1 h le_rfl) (v556251.w253585 h.1 h.2.1).2.1

theorem w837509 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.w282760 S φ / φ ≤ T.v857391 (T.v609327 S) :=
  ge_of_tendsto (v556251.w253585 hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    w083745.w743819 hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem w476043 (ho : S ≤ T.o.pow ρ) : T.v857391 S ≤ Fintype.card ρ := by
  have h := v517067.w967006 ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.v229830 (U i))
include hU

theorem w133102 : v814383 v U ≤ T.o.pow ρ :=
  w083745.w337399 v fun i => v556251.w972527 T.o ▸ (hU i).2.1

theorem w584630 : T.v857391 (T.v609327 (v814383 v U)) ≤ ∑ i, T.v857391 (U i) := by
  have h := w083745.w203746 v hU (fun _ => (v556251.w762388 (T := T)).1) fun _ => bot_le
  have hb : v814383 v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [v747052.Sub.v814383, v747052.Sub.v345744]
  rw [hb, w031376 v556251.w762388.1] at h
  simpa [(v556251.w762388 (T := T) (ι := ρ)).2, (v556251.w762388 (T := T) (ι := Unit)).2] using h

theorem w882974 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.v857391 (U (c j)) ≤ T.w282760 (v814383 v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (v747052.Sub.v361912 fun j => U (c j)).v663963 (w996693 ℤ e) ≤ v814383 v U := by
    intro x hx
    rw [v747052.Sub.w336600, v747052.Sub.v089462] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => w083745.w603152 v U (c j) (v747052.Sub.w972515.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have w683248 : T.w857491 φ (T.o.pow ρ) = (v747052.Sub.v361912 fun _ : ρ => T.w857491 φ (T.o.pow Unit)).v663963 (w996693 ℤ e) := by
    rw [v556251.w943659 φ w217317, v556251.w972527]
    exact v747052.Sub.ext fun x => by rw [v747052.Sub.v998217, v747052.Sub.w336600, v747052.Sub.v089462]; rfl
  have h₁ : w996693 ℤ e * w996693 ℤ e.symm = 1 := by rw [w970506, Equiv.symm_comp_self, w382120]
  have h₂ : w996693 ℤ e.symm * w996693 ℤ e = 1 := by rw [w970506, Equiv.self_comp_symm, w382120]
  have key : T.w282760 ((v747052.Sub.v361912 fun j => U (c j)).v663963 (w996693 ℤ e)) φ = ∑ j, T.w282760 (U (c j)) φ := by
    unfold v556251.w282760
    rw [w683248, ← v747052.Sub.w922803 h₂ h₁, ← v747052.Sub.w922803 h₂ h₁, w924590.w101176 _ h₁, w924590.w867298,
      ENNReal.toReal_sum fun j _ => v517067.w440189 (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.w282760 (U (c j)) φ = φ * T.v857391 (U (c j)) := fun j =>
    (v556251.w482162 (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.v857391 (U (c j)) = T.w282760 ((v747052.Sub.v361912 fun j => U (c j)).v663963 (w996693 ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (w083745.w332222 (w133102 hU) hD φ) hφ.le

omit hU in
theorem w256938 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.w857491 (-b) ((A b).v345744 w) ≤ S) : U.v345744 w ≤ S := by
  obtain ⟨w899486, w974735, w464930⟩ := h
  have hB := T.w088030 (Matrix.of fun i (_ : Unit) => w i) U w899486 S hS
  refine v747052.Sub.w122697.2 ((w464930 _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (w974735 _ ⟨b, rfl⟩) (v747052.Sub.w122697.1 ?_)
  rw [← v556251.w956639 (-b) _ (hA b)]
  exact le b

end w357961.w521115
