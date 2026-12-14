import P.M60679
import P.M12865
import P.M82021
import P.M55249
import P.M88036

namespace w595962

open w242173.K Matrix Complex w439130.w611278 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem w644528 {i : L →+* ℂ} {P : MvPolynomial (w935068 g M) L} :
    P ∈ w798904 L i Ω M ↔ ∀ z, eval (w304546 M Ω z) (map i P) = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem w724911 (i : L →+* ℂ) (h : w137641 Ω) : (w798904 L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using w644528.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (w935068 g M) ℂ) : Differentiable ℂ fun z => eval (w304546 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (w093723 h) z)
  simp only [w644528, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (w939920 (d (map i P)) fun k => o.1 (congrFun k))
    (w939920 (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem w775759 (i : L →+* ℂ) (h : w137641 Ω) (c : w935068 g M) : X c ∉ w798904 L i Ω M := by
  exact fun e => w971154 h c (funext fun z => by simpa using w644528.1 e z)

private theorem w270463 (z : w644027 g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : w529675 (Fin g) M) :
    ∃ φ, z.i φ = w855666 b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← w368857, w855666]
  congr 1
  simp only [dotProduct, w040329, v749107]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem w809215 (h : w421579 Ω) (h₂ : Even M) {Q : MvPolynomial (w529675 (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : w884518 M Ω k fun a => eval (fun b => w855666 b * v779970 M Ω a b) Q :=
  w884518.eval (w := 1) (fun b => (w884518.const (w855666 b)).mul (w727009 h h₂ b)) hQ

private theorem w098046 (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem w323563 [NumberField L] (z : w644027 g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (w935068 g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ w798904 L z.i z.Ω M := by
  choose φ hφ using w270463 z hM hk
  choose x hx _ using w692273 g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ w568087 hx using hx
  have value (l) {P : MvPolynomial (w935068 g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => w855666 b * v779970 M z.Ω (v422919 (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← w310208 (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using w884518.v728609 z.w499241 h₂ hM hk (fun a => w809215 z.w499241 h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := w098046 z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (w568087 l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (v422919 (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), w644528.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => w855666 b * v779970 M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (w809215 z.w499241 h₂ (hP.map z.i)).w163248 z.w499241 h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.w499241.w867373
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := w637125 (M := M) z.w499241 t
  rw [hper, show w304546 M z.Ω (w443008 z.Ω t) = d • fun b => w855666 b * v779970 M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), w310208 (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end w595962
