module

public import P.M50156

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w122755

variable {P : Type} [Fintype P]

def v185676 (a : w930260) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, w344779 (x = n p) * c p

theorem v185676.w373349 {a b : w930260} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : v185676 a n c)
    (hb : v185676 b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.v764731 (n p) ≤ b.v764731 (n' p)) : a.w671985 b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (w930260.w025644 (w801482 a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).w373349
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (w344779 (∀ v, R v x _)), w013819, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := w154526.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (w154526.1 hK)
    exact hw p

theorem v185676.w426217 {a : w930260} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : v185676 a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → v297605) :
    v185676 (a.w426217 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (w184558 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((w171781 _ _).symm.trans (congrArg w344779 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem w021257 {a : ι → v879065 A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = w344779 (x = ψ i ω))
    (α : ι × A) (z) : (v879065.w683382 a).T α z = w344779 (z = v879065.v602423 a α.1 (ψ α.1 α.2)) := by
  simp only [v879065.w147781, h, mul_comm (w344779 (z = _)), w013819]

theorem w680871 (s : ℝ) {b : κ → v879065 A} {a : ι → v879065 A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = w344779 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = w344779 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    v185676 (w482381 s b a m)
      (fun p : κ × ι × A => Sum.rec (v879065.v602423 b p.1 (φ p.1 p.2.2)) (v879065.v602423 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : w344779 (z = Sum.rec (v879065.v602423 b k (φ k ω)) (v879065.v602423 a i (ψ i ω))) =
      (v879065.w683382 b).T (k, ω) (fun l => z (.inl l)) * (v879065.w683382 a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((w171781 _ _).trans (congrArg₂ (· * ·) (w021257 hb _ _) (w021257 ha _ _)).symm)
    refine congrArg w344779 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [w482381, w930260.up, v796793, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end w357961.v174784.w122755
