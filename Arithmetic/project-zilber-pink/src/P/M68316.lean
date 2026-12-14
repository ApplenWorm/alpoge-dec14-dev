module

public import P.M40072
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w621117
open w114273
variable {V : Type} [Fintype V] [DecidableEq V] (φ : w315049 V)

section w194969
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem w946107 {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ)
    (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.w167355 S wt ≤ φ.w167355 T wt := by
  classical
  refine φ.w180106 (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (w059794.2 fun x => ?_) h0 fun x z _ hA => ?_
  · rw [hS, w679261, sum_eq_single x (fun z _ hz => ?_) (by simp)]
    · by_cases hx : T x = 0
      · exact ⟨0, by simp [hx]⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
      refine ⟨Polynomial.X ^ k * Polynomial.C (T x), ?_, by cases k <;> simp [hk]⟩
      simp [Polynomial.map_pow, prod_pow_eq_pow_sum, hk, pow_add, mul_assoc]
    obtain ⟨v, w573381⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm w573381]), zero_mul]
  · obtain rfl : x = z := funext fun v => of_not_not fun h => hA v (by simp [h])
    exact le_rfl

theorem w784391 {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ)
    (h0 : S ≠ 0)
    (h : ∀ n τ, v804236 c S n τ ≠ 0 → v804236 c' T n τ ≠ 0 ∧
      φ.val (v804236 c S n τ) + w287727 β τ ≤ φ.val (v804236 c' T n τ) + w287727 β' τ) :
    (φ.w167355 S fun v a => β v (c v a)) ≤ φ.w167355 T fun v a => β' v (c' v a) := by
  refine w944834 (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.v305056 c β h0 m
  obtain ⟨hT, hST⟩ := h m τ hτ
  have := φ.w259158 c' β' T m τ hT
  rw [mul_one, mul_assoc]
  linarith

theorem w427714 {a : ℚ} (ha : a ≠ 0)
    (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih]
    push_cast
    ring

end w194969

section w290404
variable {N N' : v394223 V} (o : V)

theorem w472590 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c := by
  refine le_antisymm (v394223.w255996 φ o h0 fun _ => le_rfl) ?_
  have := v394223.w255996 φ o h0 (w := w) (w' := fun a => w a + c) (c := -c) fun _ => by simp
  linarith

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem w646341 (N : v394223 V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) :=
  fun p q h => Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def w691570 (N : v394223 V) : v394223 V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := w646341 ho m₀ N

theorem w833929 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (w691570 ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨u, hu⟩ := h0
  refine (v394223.v994837 (N := N.cat (fun _ => true) ho m₀) (w := fun a : N.X × M => w a.1) φ o
    (fun p => ⟨p, Or.inl rfl⟩) (fun q => ⟨q.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    ⟨(u, m₀), hu⟩ fun _ => rfl).trans
    ((v394223.w370080 (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) ⟨u, hu⟩ w).trans ?_)
  simpa using w472590 φ o ⟨u, hu⟩ w (φ.g S * Real.log (Fintype.card M))

end unit

open Classical in
theorem w448049 (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ}
    {w : N.X → ℝ} (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  unfold v394223.val
  refine φ.w017735 A (fun x => ?_) (v394223.w989443 h0) fun x z hz hA' => ?_
  · simp only [w488702, v394223.w401430, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte, ← Int.cast_prod, hA, Int.cast_sum,
      Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, hc]
  · obtain ⟨u, rfl⟩ := v394223.w682687 hz
    have hp : ∏ v, A v (x v) (N.l u v) ≠ 0 := prod_ne_zero_iff.2 fun v _ => hA' v
    rw [hA u x] at hp
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero hp
    obtain rfl : x = N'.l u' := of_not_not fun hx => by simp [hx] at hu'
    simpa using hw u' u (by simpa using hu')

end w290404
end w357961.v174784.w621117
