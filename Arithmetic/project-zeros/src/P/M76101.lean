module

public import P.M50156

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w122755

variable {P : Type} [Fintype P]

def v185676 (a : w930260) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, w344779 (x = n p) * c p

theorem v185676.w373349 {a b : w930260} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : v185676 a n c) (hb : v185676 b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.v764731 (n p) ≤ b.v764731 (n' p)) : a.w671985 b := by
  unfold v185676 at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' =>
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p =>
    ⟨fun hx => funext fun v => by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' => (hq' v' hv').symm),
     fun hx v => ⟨p, by rw [hx], fun _ _ => rfl⟩⟩
  refine Relation.ReflTransGen.single (w930260.w025644
    (w801482 a.y R (fun v x₁ x₂ x₁' x₂' hx hx' => propext (exists_congr fun p =>
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' => by rw [hx' v' hv'])))
      (P := fun x x' => ∀ v, R v x x') fun _ _ => Iff.rfl) (fun x => ?_) fun x x' hT hK => ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (w344779 (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [w013819, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := w154526.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (w154526.1 hK)
    exact hw p

theorem v185676.w426217 {a : w930260} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : v185676 a n c) {M Q : Type}
    [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → v297605) :
    v185676 (a.w426217 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := by
  intro z
  dsimp only [w930260.w426217]
  rw [w184558]
  refine (congrArg (w344779 _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← w171781]
  exact congrArg (fun S => w344779 S * c p) (propext ⟨fun ⟨hq, hz⟩ => funext fun t =>
    t.rec (congrFun hz) fun k => (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem w021257 {a : ι → v879065 A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = w344779 (x = ψ i ω)) (α : ι × A) (z) :
    (v879065.w683382 a).T α z = w344779 (z = v879065.v602423 a α.1 (ψ α.1 α.2)) := by
  simp only [v879065.w147781, h, mul_comm (w344779 (z = _)), w013819]

theorem w680871 (s : ℝ) {b : κ → v879065 A} {a : ι → v879065 A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = w344779 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = w344779 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    v185676 (w482381 s b a m)
      (fun p : κ × ι × A =>
        Sum.rec (v879065.v602423 b p.1 (φ p.1 p.2.2)) (v879065.v602423 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (v879065.w683382 b).X l) (F : ∀ l, (v879065.w683382 a).X l),
      w344779 (x = Sum.rec E F) = w344779 ((fun l => x (Sum.inl l)) = E) *
        w344779 ((fun l => x (Sum.inr l)) = F) := fun E F => by
    rw [← w171781]
    exact congrArg w344779 (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => funext fun t => t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [w482381, w930260.up, v796793, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (congrArg₂ (fun u v => m k i * u * v) (w021257 hb (k, ω) fun l => x (Sum.inl l))
      (w021257 ha (i, ω) fun l => x (Sum.inr l))).trans (by ring)

end w357961.v174784.w122755
