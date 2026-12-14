module
public import P.M30483
public import P.M91282
public import P.M89008
public import P.M48199

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w408918 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def w148808 {g : w566519} (σ : L ≃ₐ[ℚ] L) (A B : v088177 g) : (L ≃ₐ[ℚ] L) → v088177 g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    w438614 := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace w285966

theorem w521121 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end w285966

namespace w178017
variable (w : w178017 L)

abbrev w464112 (sc : w816080) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.w514595 sc τ' q (a τ')

def w713064 {sc : w816080} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.w464112 sc q a)
    (X : w131897 → w778835 w.D q) : w.W.M.F :=
  w381257 Finset.univ fun τ' => (J τ').Y X

def w551967 {σ : Type} [Fintype σ] {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w464112 sc (q α) (a α)) (X : ∀ α, w131897 → w778835 w.D (q α)) :
    w.W.M.F :=
  w381257 Finset.univ fun α => w.w713064 (J α) (X α)

theorem w453859 (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : w131897 → w778835 w.D q) (o : w131897) :
    w.w623945 τ X o = τ • w.w623945 1 X o := by
  simp only [w623945]
  rw [w763783 w.toExt τ, w763783 w.toExt 1, one_smul]

theorem w448164 {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) :
    Function.Bijective (w099053 (w.v072991 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  w459325 (w.w564355 P hP) (w.w834790 P hP n) (w.v072991 1)

theorem w715382 {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.w623945 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let w770129 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (w770129 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let w673928 : (k : ν × w.D) → w131897 → ZMod (w770129 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → w778835 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (w770129 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w327966 : w369767 fun o k => w673928 k o := w357961.w080701.w063112.w523873 hX e
  obtain ⟨w270133, w904687, w655835⟩ := w883580.w177933 (σ := ν × w.D) (q := w770129) (X := w673928) w327966 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → w778835 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : w131897 → ν → w778835 w.D m := fun o => e' fun k => w270133 k o
  have hY : w369767 Y := w357961.w080701.w063112.w523873 w904687 e'
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  refine ⟨fun i o => w099053 (w.v072991 1) w528699 (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert w323099 (w.v072991 1) w528699 hb hY
  · have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
    have hsub : ∀ o, w099053 (w.v072991 1) w528699 (Y o α) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o) →
        ∃ j : w.D, w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have w373938 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [w373938, hrd]
      simp only [w099053, w528699, w623945, w883580.Field.w136914, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc v780494 (fun o => w099053 (w.v072991 1) w528699 (Y o α) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o))
        ≤ v780494 (fun o => ∃ j : w.D, w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, v780494 (fun o => w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o) :=
          w285966.w521121 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (w655835 (α, j)).trans ?_
          have w307765 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) w307765 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end w178017

end w883580.Field.v690086
