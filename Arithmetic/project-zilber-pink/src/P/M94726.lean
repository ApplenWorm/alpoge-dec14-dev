module
public import P.M01645
public import P.M24116
public import P.M35367
public import P.M39743

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w231364

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

theorem w784825 (ha : w849085 n a) (hE : w369767 E) :
    w080701.w623087 (w532075 W n E) (w255659 S n a E) (w901719 D n (fun i => w883580.v036057 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, w579418⟩ := ha
  have hp : 3 ≤ p := by have := S.w868376; omega
  have hγ : ∀ m, w727035 p (w434301 p a m) := fun m =>
    w231364.w136054 ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have w800715 : ∀ m i, w485894 p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact w485894.const (p := p) 0
  obtain ⟨w760178, w421561, -⟩ := w369767.w503276 hE (v724198.w873154 hE.1)
  obtain ⟨w339905, -, -, w028350, -⟩ := w802348 (D := D) hE w421561
  have w287891 := (S.w152097 hE).1
  have w243701 := w695525.w770315 (D := D) hE
  have w327841 : ∀ m, m < n → S.G (w434301 p a m) n (m + 1) E ∈ {x | Cone (S.w083519 n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have w376406 : ∀ m, w901719 D n (low p a m) E ∈ w695525.w604208 D E := fun m => ⟨_, w800715 m, rfl⟩
  have w439409 : ∀ k m, m < k → k < n → w530770 (S.G (w434301 p a k) n (k + 1) E) (S.G (w434301 p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * w025060 p (w434301 p a k) (w434301 p a m) := by
    intro k m w062960 w999132
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have w697530 : ∀ k m, m < k → k < n → w530770 (w901719 D n (low p a k) E) (w901719 D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * w025060 p (w434301 p a k) (w434301 p a m) := by
    intro k m w062960 w999132
    rw [(w625531 (D := D) (w800715 k) (w800715 m) 1 hE).2.2]
    have w220495 : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then w025060 p (w434301 p a k) (w434301 p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [w025060, v873289.w288990 D hp]
    rw [Finset.sum_congr rfl w220495, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → w080701.w623087 (w532075 W n E)
      (w381257 (Finset.range k) fun m => S.G (w434301 p a m) n (m + 1) E)
      (w381257 (Finset.range k) fun m => w901719 D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, w368836.w715694]; exact w623087.v419109 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, w560912.w746031 (w532075 W n E) (w735784 W n w760178 E)
          (w381257 (Finset.range j) fun m => w901719 D n (low p a m) E) := fun j => by
        rw [w695525.w218713 (D := D) hE _ fun q i => w800715 q i]
        exact w028350 _ fun i => by rw [Finset.sum_apply]; exact w093637 _ fun q => w800715 q i
      have w490542 : w530770 (w381257 (Finset.range k) fun m => w901719 D n (low p a m) E) (w901719 D n (low p a k) E) ≤
          w530770 (w381257 (Finset.range k) fun m => S.G (w434301 p a m) n (m + 1) E) (S.G (w434301 p a k) n (k + 1) E) := by
        rw [w044525, w044525 (w381257 _ _), (w243661 w243701 (w376406 k) k fun i _ => w376406 i).2,
          (w243661 w287891 (w327841 k (by omega)) k fun i hi => w327841 i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [w697530 k m hm (by omega), w439409 k m hm (by omega)])
      rw [w368836.w447227 w287891 fun i hi => w327841 i (by omega),
        w368836.w447227 w243701 fun i _ => w376406 i]
      have hk' : w080701.w623087 (w532075 W n E) (S.G (w434301 p a k) n (k + 1) E) (w901719 D n (low p a k) E) :=
        S.w723925 (hγ k) (by omega) hE
      exact (w885876 w339905 (hY k) (w028350 _ (w800715 k)) (ih (by omega)) hk').2 w490542
  have hsum : (w381257 (Finset.range n) fun m => w901719 D n (low p a m) E) =
      w901719 D n (fun i => w883580.v036057 p (a i)) E := by
    rw [w695525.w218713 (D := D) hE _ fun q i => w800715 q i]
    refine w695525.w057658 (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact w805257 hanti w579418 hi μ
  rw [← hsum]
  exact key n le_rfl

theorem w533841 (hA : ∀ α, w849085 n (A α)) (hF : w369767 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (v896483 S n A F).v008408 ∧
      ∫ t, t ^ (2 * k) ∂(v896483 S n A F).v008408 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * w225675 (v896483 S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.w868376; omega
  let E : σ → w131897 → ZMod (p ^ n) := fun α ω => F ω α
  have hE : w369767 fun ω α => E α ω := hF
  obtain ⟨w413653, hind⟩ := w834876.1 hE
  have w469651 : ∀ α i, w485894 p (w883580.v036057 p (A α i)) := fun α i =>
    (w231364.w136054 ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have w752278 : ∀ α, w080701.w623087 (w532075 W n (E α)) (w255659 S n (A α) (E α))
      (w901719 D n (fun i => w883580.v036057 p (A α i)) (E α)) := fun α => w784825 S (hA α) (w413653 α)
  have hdx := fun α => w623087.w117678 (D := D) (w413653 α) hp (w469651 α) (w752278 α)
  have hdy := fun α => w623087.w117678 (D := D) (w413653 α) hp (w469651 α)
    (w623087.v419109 (w532075 W n (E α)) (w901719 D n (fun i => w883580.v036057 p (A α i)) (E α)))
  have hN := w957559 (x := fun α => w255659 S n (A α) (E α))
    (y := fun α => w901719 D n (fun i => w883580.v036057 p (A α i)) (E α)) (V := fun α => w532075 W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (w005909 S (hA α)).eqv.v062926 (w413653 α)⟩)
    (fun α => ⟨(w309439 (D := D) (j := n) (w469651 α)).w252960 _ (w413653 α),
      (w309439 (D := D) (j := n) (w469651 α)).eqv.v062926 (w413653 α)⟩)
    (fun α => w027643 (W := W) (w413653 α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) w752278
  obtain ⟨𝒦, w209780⟩ := w904035 D hE
  have hb : ∀ α, ∀ i < n, D.w173384 (w883580.v036057 p (A α i)) (w117678 p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    w209780.w173384 (w469651 α i) α i hi
  have hY : (w381257 Finset.univ fun α => w901719 D n (fun i => w883580.v036057 p (A α i)) (E α)) =
      D.w228578 (fun q : σ × Fin n => w883580.v036057 p (A q.1 q.2)) (fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) := by
    have w728137 := w886462 w209780.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.w173384 (w883580.v036057 p (A q.1 q.2)) (w117678 p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at w728137
    unfold v873289.w228578
    rw [w728137]
    refine w368836.w660159 fun α _ => ?_
    exact w368836.w593050 w209780.flat (hb α)
  have hU : w369767 fun ω (q : σ × Fin n) => (w117678 p q.2 ∘ E q.1) ω := w695525.w775807 hE
  have hsub : w523772 (w381257 Finset.univ fun α => w901719 D n (fun i => w883580.v036057 p (A α i)) (E α)) := by
    rw [hY]
    exact v873289.w275188 D (γ := fun q : σ × Fin n => w883580.v036057 p (A q.1 q.2)) (fun q => w469651 q.1 q.2)
      (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) hU hp
  obtain ⟨w451795, w254702, -⟩ := hN.v008408
  have hk := hsub k
  rw [← w451795, ← w254702] at hk
  exact hk

end w883580.Cone
