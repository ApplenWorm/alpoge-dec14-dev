module
public import P.M39036
public import P.M82382

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p]

structure w038900 (M : w794575 p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (w274735 p k)[X][Y]
  Q : α → (w274735 p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  w973594 : s ∈ Submodule.span (w274735 p k) (Set.range E)
  w443503 : x * s ∈ Submodule.span (w274735 p k) (Set.range E)
  w894113 : M.red s ≠ 0
  w881421 : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  w477668 : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  w346957 : w903725 k (M.red x)

namespace w038900
variable {M : w794575 p k K A} {E : α → A} (c : w038900 M E) {P : v921748 k K}

def w767388 (P : v921748 k K) : Prop := w966096 (M.red c.x) (M.red c.y) (w333576 c.G) P

omit [CharP K p] in
theorem w149667 : aevalAeval (M.red c.x) (M.red c.y) (w333576 c.G) = 0 := by
  rw [← M.w920808, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem w253460 {S : Subring A} (hl : ∀ l, algebraMap (w274735 p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (w274735 p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem w767388.w135220 (h : c.w767388 P) : P.1 (M.red c.y) ≤ 1 :=
  w001267 P (w312797 c.monic) c.w149667 h.1

omit [CharP K p] in
theorem w767388.w667725 (h : c.w767388 P) :
    ∃ b, M.w920740 E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.w881421 a)
    simp only [map_mul, map_pow, M.w920808, w187239] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (w090161 P h.1 h.w135220 _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.w894113
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra w264725
    simp only [not_exists, not_le] at w264725
    have key : ∀ u ∈ Submodule.span (w274735 p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact w264725 a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.w539188]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w425345 P _)) hu
    exact lt_irrefl _ (key _ c.w973594)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem w767388.w401345 (h : c.w767388 P) {φ : M.Lift} (hφ : P.1 (φ.v645221 c.x) ≤ 1) : P.1 (φ.v645221 c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ v756084 p P.1.integer :=
    w122485.2 ⟨by rw [φ.w312609]; exact h.1, hφ⟩
  have hF : ∀ i j, ((w413962 (algebraMap k K) c.G).coeff i).coeff j ∈ v756084 p P.1.integer := by
    intro i j
    simp only [w413962, coeff_map, coe_mapRingHom]
    exact w816095 (fun a => w425345 P a) _
  have hQ : ∀ i, ((w413962 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      v756084 p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have w000881 : ∀ H : (w274735 p k)[X][Y], ((w413962 (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.w937409]
  have h0 : ((w413962 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [w000881, c.aeval_eq_zero, map_zero]
  have hy0 : w038842 (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.w312609]; exact h.w135220
  have hd : w038842 ((derivative ((w413962 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G)) := by
    rw [derivative_map, ← w842608, w000881, φ.w312609, M.w920808, w187239]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G))) = 1 := h.2
  have w713276 : aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := w563036 hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ w713276)
  exact (w122485.1 hmem).2

omit [CharP K p] in
private theorem w767388.w675248 (h : c.w767388 P) {φ : M.Lift} (hφ : P.1 (φ.v645221 c.x) ≤ 1)
    (hy : P.1 (φ.v645221 c.y) ≤ 1) (Q : (w274735 p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ v756084 p P.1.integer :=
  w253460 (S := (v756084 p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.w375067]
      exact w816095 (fun a => w425345 P a) l)
    (w122485.2 ⟨by rw [φ.w312609]; exact h.1, hφ⟩)
    (w122485.2 ⟨by rw [φ.w312609]; exact h.w135220, hy⟩) Q

theorem w767388.v905599 (h : c.w767388 P) {φ : M.Lift} (hφ : P.1 (φ.v645221 c.x) ≤ 1) : M.v024771 E P φ := by
  have hm := h.w675248 hφ (h.w401345 hφ)
  have w905690 : IsUnit c.s := M.w945283 _ c.w894113
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.w920808, w187239]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.w945283 _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ v756084 p P.1.integer := by
    refine w798337 (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.w312609, M.w819424]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ v756084 p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have w694113 := Ring.mul_inverse_cancel _ w905690
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.w881421 a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * w694113
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.w667725
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.w894113
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.w819424, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.w945283 _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ v756084 p P.1.integer := by
    refine w798337 (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.w312609, M.w819424]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.w945283 _ hb.1
  refine w794575.w214498 hb fun a => ?_
  have w784294 := Ring.mul_inverse_cancel _ hwu
  have w779527 := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * w784294 +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * w779527
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (w122485.1 hmem).2

theorem w767388.w548865 (h : c.w767388 P) : c.x ∈ M.w557198 E P := by
  obtain ⟨b, hb, hbs⟩ := h.w667725
  have w573381 : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.w819424, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.w894113)]
  exact w794575.w389495 (w794575.w106002 hb c.w973594) w573381
    (w794575.w106002 hb c.w443503) (mul_assoc _ _ _).symm

theorem w767388.w472990 (h : c.w767388 P) : c.y ∈ M.w557198 E P :=
  w794575.w516121.2 fun φ hφ =>
    ⟨h.w135220, h.w401345 (w794575.w516121.1 h.w548865 φ hφ).2⟩

theorem w767388.w729564 (h : c.w767388 P) (Q : (w274735 p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.w557198 E P :=
  w253460 (S := (M.w557198 E P).toSubring) (fun l => (M.w557198 E P).algebraMap_mem l)
    h.w548865 h.w472990 Q

end w038900
end w439130.w250134
