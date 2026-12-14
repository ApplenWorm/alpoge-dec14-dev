module
public import P.M30587
public import P.M72177

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835.v861911
open NumberField Height Module MvPolynomial w439130.V.w618655 w439130.V.w874488.v798222

private theorem w462417 {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : v861911 r p γ K)
  {F : Type} [Field F] (z : w439130.V.v294081 K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (w908940 : ∀ i, (X.W i)⁻¹ ∈ z.A) (w107972 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA w908940 w107972

theorem w199855 (l : Fin (r + 1)) : z.val (X.v932159 l) = x l := w107972 (.inr l)

theorem w237097 (b l : Fin (r + 1)) : X.v455516 b l ∈ z.A := by
  rw [v455516, div_eq_mul_inv]; exact mul_mem (hA _) (w908940 _)

theorem w893250 (b l : Fin (r + 1)) : z.val (X.v455516 b l) = w577403 x b l := by
  rw [v455516, div_eq_mul_inv, v932159, v932159, v939105 z (hA (.inr l)) (w908940 (.inr b)), w107972 (.inr l), w577403, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.v932159 b = 0
  · have hxb : x b = 0 := by rw [← X.w199855 z hA w908940 w107972, hb, v767216]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, v767216, hxb, inv_zero]
    rfl
  · rw [(v122144 z (hA _) (w908940 _) hb).1, w107972 (.inr b)]
    rfl

theorem w753118 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.w185648 b ε l ∈ z.A := by
  unfold w185648; split_ifs
  · exact add_mem (one_mem _) (X.w237097 z hA w908940 w107972 b l)
  · exact X.w237097 z hA w908940 w107972 b l

theorem w668384 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.w185648 b ε l) = X.w823159 x b ε l := by
  unfold w185648 w823159; split_ifs
  · rw [v854966 z (one_mem _) (X.w237097 z hA w908940 w107972 b l), v511997, X.w893250 z hA w908940 w107972]
  · exact X.w893250 z hA w908940 w107972 b l

theorem w821841 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.v668546 b ε l ∈ z.A := by
  unfold v668546; split_ifs
  · exact one_mem _
  · exact X.w753118 z hA w908940 w107972 b ε l

theorem w545122 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.v668546 b ε l) = X.w586339 x b ε l := by
  unfold v668546 w586339; split_ifs
  · exact v511997 z
  · exact X.w668384 z hA w908940 w107972 b ε l

theorem v616541 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine w462417 z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.w237097 z hA w908940 w107972 b j

theorem w270458 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.w112503 c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.v455516 b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.w237097 z hA w908940 w107972 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.v455516 b) a)) = Sum.elim c (w577403 x b) := by
    funext a
    rcases a with j | j
    · exact w107972 (.inl j)
    · exact X.w893250 z hA w908940 w107972 b j
  rw [coeff, (w921950 z _ hm _).2, w112503, he]

theorem w851292 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.v761929 b ε φ a) = X.w930586 c x b ε φ a := by
  rcases a with j | t
  · exact w107972 (.inl j)
  · exact X.w668384 z hA w908940 w107972 b ε (φ t)

theorem w437119 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538)
    (w513829 : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (w439130.V.w693344 (fun a => w107538 a) (X.v761929 b ε φ)) := by
  have w529691 : X.v932159 b ≠ 0 := fun h => hb (by rw [← X.w199855 z hA w908940 w107972, h, v767216])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.v668546 b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.v616541 z hA w908940 w107972 _ _ _) (X.w821841 z hA w908940 w107972 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.w701876 hX w197245 b w529691 ε s, v082918 z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (w513829 (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [v939105 z (mul_mem (hP φ) hU) (w513829 (b, ε, φ)), v939105 z (hP φ) hU,
    w427006 z _ _ fun t => mul_mem (X.v616541 z hA w908940 w107972 _ _ _) (X.w821841 z hA w908940 w107972 _ _ _),
    w427006 z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [v939105 z (X.v616541 z hA w908940 w107972 _ _ _) (X.w821841 z hA w908940 w107972 _ _ _),
      X.w270458 z hA w908940 w107972, X.w545122 z hA w908940 w107972]
  · exact Finset.prod_congr rfl fun j _ => w107972 _

end w387988.w430892.w698835.v861911
