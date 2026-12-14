module
public import P.M48503
public import P.M60378
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w023077
open MvPolynomial w439130.V.w618655 w473788

variable (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem w933557 {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem w195770 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : w309589 S.E ξ y) {P Q :
    S.G.v294081 Ω}
    {p q : S.G.v294081 S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.v753664 fun l => aeval ξ (a
        l))
    (hQ : Q.v753664 fun l => aeval ξ (b l)) (hp : p.v753664 fun l => aeval y (a l)) (hq : q.v753664 fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).v753664 (fun l => aeval ξ (c l)) ∧ (p - q).v753664 fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have w000881 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [w933557]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [w000881]; exact hj
  have w218222 : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← w000881]; exact w218222)
    simp only [← w000881] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← w000881] at h
    exact h

theorem w767202 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : w309589 S.E ξ y) {P :
    S.G.v294081 Ω}
    {p : S.G.v294081 S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.v753664 fun l => aeval ξ (a l))
    (hp : p.v753664 fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).v753664 (fun l => aeval ξ (c l)) ∧ (n • p).v753664 fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := w195770 S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := w195770 S hs hz hc hz' hc'
    obtain ⟨e, he, w681963⟩ := w195770 S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at w681963

theorem w171196 {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.v294081
    Ω).v753664 x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
  have h0 : (0 : S.G.v294081 Ω).v753664 fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, w960908⟩ := hx.w317189 h0
  have w882716 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun w960908 o
  have w615261 : e o ≠ 0 := fun h => hu (by rw [← w882716, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun w960908 l
  rw [map_div₀, hl, w882716]
  field_simp

theorem w956022 {η : S.G.v294081 Ω} (h : (0 : S.G.v294081 Ω).w440010 S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, w872672⟩ := v294081.w940428 S.homogeneous η
  obtain ⟨-, c, -, w501297⟩ := v294081.w940428 S.homogeneous (0 : S.G.v294081 Ω)
  have hc0 : c o ≠ 0 := v294081.w440010.v915263 h w501297 w872672 (by rw [hx.2.1]; exact one_ne_zero)
  have w941892 : (0 : S.G.v294081 Ω).v753664 ((c o)⁻¹ • c) := w501297.smul (inv_ne_zero hc0)
  have w604947 : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := w171196 S w941892 w604947
  have w217862 := (v294081.w486827 w941892 w872672 w604947 hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := w217862 (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at w872672
  exact w872672.ext w941892

theorem w544540 : (0 : S.G.v294081 S.E) ∈ S.w213036 (0 : S.G.v294081 Ω) := by
  have h := S.w052213 (Algebra.ofId S.E Ω) (0 : S.G.v294081 S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem w216671 [CharZero Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.v753664 ξ) (hIn : S.ω.w402805 o ξ) {n : ℕ} (hn : n ≠ 0) (w683593 : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine w671996.w832477 fun D => ?_
  have w107972 : ∀ a, S.ω.v080867 a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.v489398 S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.v489398 S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [w683593, map_zero] at h2
    rw [← S.G.w326862 S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.v489398 S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) w107972 l

end w387988.w430892.w023077
