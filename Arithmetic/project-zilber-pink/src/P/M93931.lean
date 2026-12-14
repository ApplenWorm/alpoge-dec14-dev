import P.M76546
import P.M07487
import P.M69756
import P.M25418
import P.M09462

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w287858
open w581521 w581521.w063846 MvPolynomial w399838.w558391 w909238
open K (w219439 v921748 w673381 w975141 w946645 o097893)
theorem w758478 {κ μ : Type} [Fintype κ] [Fintype μ] {b : ℕ} {a : μ → MvPolynomial κ ℂ} (h : ∀ m, v071449 b (a m)) : w704041 ℂ b (v644959 a) := fun j =>
  ⟨rename (·, ()) (a j.1), w060607.w100780 (Prod.mk_left_injective ()) (h _), fun y => (eval_rename (·, ()) (fun j => y j.1) _).symm⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w685942 (w296653 : K.w879633) {κ : Type} [Fintype κ] {r l b : ℕ} (B : w524132 b) (c : Fintype.card κ ≤ b) (r1 : r ≤ b) (l1 : l ≤ b)
    {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ∀ m, v071449 b (a m)) {Y : (κ → ℂ) → Prop} (d : w671894 b Y) {𝒢 : Set (MvPolynomial κ ℂ)}
    (g : ∀ P ∈ 𝒢, v071449 b P) : w671894 (A 30 b) fun p : Unit × (Fin r → ℂ) => ∃ u, Y u ∧ (∀ (s : ℂ) (P : 𝒢), v644959 (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ v644959 a u = s • fun m : Fin r × Fin r => p.2 m.1 * p.2 m.2 ^ l := by
  have := w296653.w975141 B
  have : w219439 (w975141 B) (Fintype.card κ) 0 := ⟨c⟩
  have : w219439 (w975141 B) r 0 := ⟨r1⟩
  have : w219439 (w975141 B) l 0 := ⟨l1⟩
  have := (v921748.v376620 (s := w975141 B) (w758478 h)).comp
  have := fun P : 𝒢 => (v921748.v376620 (s := w975141 B) (w758478 (a := fun _ : Unit => P.1) fun _ => g _ P.2)).comp
  have := (w673381.v376620 (s := w975141 B) d).comp
  exact w946645 (w975141 B) 30

theorem w754313 (w296653 : K.w879633) (w001567 : K.w660895) (fl : K.w663842) (w085240 : K.w061500) : w098132 := by
  rintro D κ _ r θ θ' Θ k l a b _ h B c r1 l1 pa d ⟨𝒢, g, rfl⟩
  have I := ((w001567 Unit (Fin r) _ _ () ((w975141 B).w774495 30) (o097893 (w975141 B) _ 30) ((Fintype.card_fin r).trans_le (r1.trans (w060607.w214441 30 b)))
    (w685942 w296653 B c r1 l1 pa d g)).2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  have e : {x : Fin r → ℂ | ∃ u, u ∈ w915899 D.X θ ∧ (∀ (s : ℂ) (P : 𝒢), v644959 (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ v644959 a u = s • fun m : Fin r × Fin r => x m.1 * x m.2 ^ l} =
      w915899 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ := Set.ext fun x => by
    constructor
    · rintro ⟨_, ⟨y, u, t, t0, rfl⟩, z, s, s0, e⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      obtain ⟨j, n⟩ := Function.ne_iff.1 (h.inv y u).1
      have q : ∀ i, s * (x i * x j ^ l) = t ^ k * (s' * (Θ y i * Θ y j ^ l)) := fun i =>
        (congrFun e (i, j)).symm.trans ((w228282.w145791 (h.hom.2 _) t _).trans (congrArg _ (congrFun e' (i, j))))
      have w : t ^ k * s' * Θ y j ^ l ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ t0) s1) (pow_ne_zero _ n)
      have v : s * x j ^ l ≠ 0 := fun v => mul_ne_zero w n (by linear_combination x j * v - q j)
      refine ⟨y, ⟨u, fun P m s => ?_⟩, _, div_ne_zero w v, funext fun i => ?_⟩
      · have := congrFun (z (s / t) ⟨P, m⟩) ()
        rwa [smul_smul, div_mul_cancel₀ _ t0] at this
      · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v]
        linear_combination q i
    · rintro ⟨y, ⟨u, z⟩, t, t0, rfl⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      refine ⟨_, ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩, fun s P => funext fun _ => z _ P.2 s, s' / t ^ (l + 1),
        div_ne_zero s1 (pow_ne_zero _ t0), e'.trans (funext fun m => ?_)⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  replace I := (congrArg (fun Z => vanishingIdeal ℂ Z = Ideal.span {f ∈ vanishingIdeal ℂ Z | v071449 ((w975141 B).v836415 39) f}) e).mp I
  obtain ⟨-, -, η, a1, -, -, a3, -⟩ := fl _ {z | w123946 ((w975141 B).v836415 39) z} ((w975141 B).w774495 39) fun _ h => h
  have w057762 := fun G : MvPolynomial (Fin r) ℂ => w057762 (c := (w975141 B).v836415 40) (G := G) w085240 a3 (o097893 (w975141 B) _ 60) (o097893 (w975141 B) _ 60)
  refine ⟨η, w728843 (w060607.w758391 a1 ((w975141 B).up (i := 40) (j := 60))), {H | w117227 (A 60 b) H ∧ ∀ x ∈ w915899 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ,
    eval (s • θ y) P = 0} Θ, aeval (fun o => o.elim η x) H = 0}, fun _ h => h.1, Set.ext fun y => and_congr_right fun u =>
      ⟨fun z H m x v => m.2 x ?_, fun z G m s => ?_⟩⟩
  · rw [h.cone y u] at v
    obtain ⟨_, rfl, v⟩ := v
    exact ⟨_, ⟨u, z⟩, v⟩
  have g2 : vanishingIdeal ℂ (w915899 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ) ≤ RingHom.ker (eval (Θ y)) :=
    I.trans_le (Ideal.span_le.2 fun f v => let ⟨H, s, e⟩ := w057762 f v.2
      (e _).1 (z H ⟨s, fun x w => (e x).2 (v.1 x w)⟩ _ ((h.cone y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩)))
  obtain ⟨-, t, j, P, p1, p2, w042049⟩ := h.inv y u
  refine one_smul ℂ (s • θ y) ▸ (v532100 G _).2 (fun n o => ?_) 1 one_ne_zero
  have v := homogeneousComponent_isHomogeneous n G
  have z' : ∀ x ∈ {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}, eval (θ x) (homogeneousComponent n G) = 0 :=
    fun x u => (v532100 G _).1 (fun s _ => u.2 G m s) n o
  generalize homogeneousComponent n G = G at v z'
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (w042049 x u).2 z
    rw [w228282.w979088, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (w042049 x u).1 i, mul_comm], w228282.w145791 v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have : eval (Θ y) (bind₁ P G * P t) = 0 := g2 (by
    rintro _ ⟨x, u, s, -, rfl⟩
    exact (w228282.w145791 ((v.aeval P p1).mul (p1 t)) s _).trans (mul_eq_zero_of_right _ ((map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (z' x u))))))
  exact (w228282.w145791 v s _).trans (mul_eq_zero_of_right _
    ((key y u p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)))
end w399838.w881619.w287858
