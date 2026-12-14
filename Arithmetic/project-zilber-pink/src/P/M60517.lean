import P.M11062

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962)
variable {T : w534253} {D D' : w063846} {o : w057085 T D} {α : w892880 D'.n D.n ℚ} {C : D'.v410370} {m : T.w558391} {x : T.X} {g g' : T.G} {γ γ' : w473129 D'.n}

theorem w173432 (h : α * o.mat g = w277309 γ.1 * α) (h' : α * o.mat g' = w277309 γ'.1 * α) : α * o.mat (g * g') = w277309 (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, w418333, Matrix.mul_assoc]
theorem w560915 : α * o.mat 1 = w277309 (1 : w473129 D'.n).1 * α := by rw [map_one, Matrix.mul_one, show w277309 _ = 1 from w533388, Matrix.one_mul]
theorem w762691 (h : α * o.mat g = w277309 γ.1 * α) : α * o.mat g⁻¹ = w277309 γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (w619373 γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem w745105 (h : α * o.mat g = w277309 γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = w277309 (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using w560915
  | succ e a => simpa only [pow_succ] using w173432 a h
theorem w199244 (t : ℂˣ) (x : T.X) : v749107 o α (t • x) = v749107 o α x := congrArg (v159054 α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem w485636 {E : w063846} {β : w892880 E.n D.n ℚ} {δ : w892880 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : v749107 o β (g • x) = v159054 δ (v749107 o α x) := by
  rw [v749107, v749107, o.eqv, ← w354353, ← w354353, h]
theorem w193368 (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.w231077 g (m.z i) x, m.w053239 i g a]
theorem w091934 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.w096560 x; Units.ext ((mul_eq_right₀ n).1 ((w395293 t x i).symm.trans (h i)))
theorem w895602 {V : ValuationSubring ℂ} (r : m.v542217 w340002 x) {t : ℂˣ} (h : m.w300491 V (t • x)) : ∃ s : ℂˣ, m.w300491 V (s • x) ∧ m.v542217 w340002 (s • x) := by
  obtain ⟨c, k, u⟩ := (w074953.1 h).2
  obtain ⟨i, q⟩ := v928440 k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.v791575 (by simp [e]), fun j => ?_⟩
  simpa [w395293, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem w834386 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, w382937⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using w382937 i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (w382937 l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def v122109 (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def v665522 (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (v122109 e l j)) * m.z (v122109 e j j) ^ (r - A.card)
theorem w258739 (A : Finset (Fin r)) (j : Fin r) : T.v593690 r (v665522 e A j) := fun s x => by
  simp only [v665522, map_mul, map_prod, map_pow, w395293, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem w157449 (i) : T.ev x (m.z i) = T.ev x (m.z (v122109 e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, v122109, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem w140450 : T.ev x (m.z (v122109 e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.w096560 x; k (by rw [w157449 h n, z, zero_mul])
theorem v433296 (l l') : T.ev x (m.z (v122109 e l l')) = T.ev x (m.z (v122109 e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [w157449 h n]
  simp only [v122109, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem w390467 (A : Finset (Fin r)) (l) : T.ev x (v665522 e A l) =
    T.ev x (m.z (v122109 e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [v665522, map_mul, map_prod, map_pow, v433296 h n l, Finset.prod_congr rfl fun k _ => v433296 h n k l]
  generalize T.ev x (m.z (v122109 e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem w687568 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (v122109 e j j)))) ∧
      ∀ A l, N (T.ev x (v665522 e A l)) ≤ N (T.ev x (m.z (v122109 e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [w157449 h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [w390467 h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem w050597 (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (w687568 h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [w157449 h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (w140450 h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem w875123 : w992922 := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, w747348, w583709⟩ := w790773 h
  obtain ⟨a, e, v, cd, ch⟩ := is.w644741
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (v749107 o α x) (e i j) := v
  have mem : ∀ x, v749107 o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (w199244 s x).symm⟩, fun p w => w361497.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => w485636 k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : v749107 o α x = y := (congrArg _ q).trans ((w354353 α β y).symm.trans (by rw [w583709, w221738]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (w140450 (v x) n))⁻¹ • x, w199244 _ _, fun r i => ?_⟩
    rw [w395293, w157449 (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (w140450 (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (v122109 e l j)) (r (v122109 e l' j)))
    rwa [v433296 (v x) n l, v433296 (v x) n l', mul_div_mul_left _ _ (w140450 (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [v749107, ← w354353, w747348, w221738] using congrArg (v159054 β) q
  · obtain ⟨j, n, u⟩ := w834386 w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (w050597 (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (v122109 e l j) 1 + .single (v122109 e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨v122109 e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [v122109]⟩⟩, fun i s =>
        (w050597 (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (v749107 o α x) l / C.θ 3 (v749107 o α x) j) = 1 ∧ i = v122109 e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [v122109, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (w138600 (w138600 h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, w583709, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.w499190 N, α * o.mat g = w277309 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, w173432 b d⟩⟩,
      1, one_mem _, w560915⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, w762691 b⟩⟩
    obtain ⟨M, m1, -, w066881⟩ := (v473848 D D' α (w285445 h)).2 N p
    have l : m.v080436 A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (w066881 γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.w499190 g).2 ⟨γ, w912113 t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.w499190 g).1 g.2
        ⟨_, w784756 (mul_mem (mul_mem c (w912113 t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using w661364 δ.mul_inv (w751940 a)), w173432 (w173432 f b) (w762691 f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al w269440 => ?_⟩
    obtain ⟨G, _, _, -, κ, w592866, w456038, cd, -⟩ := l.v738330 ⊤
    haveI := Fact.mk hq
    obtain ⟨s, w041592⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ w269440)
    obtain ⟨g, rfl⟩ := w592866 s
    obtain ⟨γ, c, f⟩ := (is.w499190 g).1 g.2
    obtain ⟨n, n1, w570428⟩ := v121985 hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ w608540)
    exact n1 (w041592 ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((w456038 _).2 ⟨_, w784756 (pow_mem c n) w570428, w745105 f n⟩)))

theorem w623099 : w270291 := by
  intro T D D' o α C m h is
  obtain ⟨w747348, w583709, -⟩ := w875123 T D D' o α C m h is
  obtain ⟨ζ, w276667, mk⟩ := is.w083164
  refine ⟨ζ, w276667, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, w302158, w001209, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have w476996 : ∀ {x x'}, T.w737117 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.w053239 i g (l.le a), w001209]
  have key : ∀ x x' v, C.w180751 σ (v749107 o α x) (v749107 o α x') v → w217210 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.w737117 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (w917721 b (w125699 c))
    simpa [w091934 fun i => (w476996 q i).trans (e i).symm] using q
  refine ⟨Φ, w302158, w001209, fun f r g a => w652441 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := w640732 v674970 (T := w964141 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (w583709 x').1
  obtain ⟨x, rfl, -⟩ := w747348 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.w499190 _).1 (inv_mem a)
  have w617143 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [w395293, ← w476996 q i]
  rw [← w199244 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (w917721 e c) w617143 _ (m.w708764.1 (l.w006465 ⊤ a (w480886 r))).1, w001073, w001073]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (w661364 γ.mul_inv (w917721 e c)) (fun i => by rw [w193368 (inv_mem a), w193368 (inv_mem a), w617143]) f r).symm
  rw [w485636 w, w485636 w, w149260, w149260]
  exact w530497 ((v674970 _ (w964141 C) _ _ _ _ n).2.2.1 γ t).2 t

theorem w208799 (m : T.w558391) {f : T.R} (d : T.v593690 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin w340002 (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.w096560 x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.v593690 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.w617143 j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem w578897 (D : w063846) : ∃ d, w940399 D D d 1 := by simpa only [show w277309 (1 : w473129 D.n).1 = 1 from w533388] using w508714 (one_mem (D.w499190 3))
theorem w719260 (w845117 : w930257) {D : w063846} (C : D.v410370) : ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := w845117 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨w578897 D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem w487786 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : w295602 D.n ℝ} (h : w810138.w478944 (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.w987572 D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.w987572, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem w340529 : w740424 := by
  intro dep fin w845117 w124419 w375114 w059037 D C
  obtain ⟨T, o, m, is⟩ := w719260 w845117 C
  obtain ⟨w747348, w583709, w462446, w810668, -⟩ := w059037 T D D o 1 C m (w578897 D) is
  obtain ⟨a, e, v, -⟩ := is.w644741
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (v749107 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => w535198 ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => w462446 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => w208799 m (w230087 (g := g t.1) (m.w617143 t.2))
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ w253539)
  obtain ⟨A₀, a0, -⟩ := B.model.w344779 _ w253539
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => w375114 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (v665522 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using w288762 (w258739 e t.1 t.2) (w524589 (m.w617143 (v122109 e t.2 t.2)) (C.r 3)))
    (fun i => w524589 (w230087 (w258739 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (w583709 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := w834386 nnnormHom (B.model.ne _ (w583709 x).1)
      obtain ⟨j', n', u'⟩ := w834386 nnnormHom (B.model.ne _ (w583709 (g i • x)).1)
      obtain ⟨A, k', w382937⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (v749107 o 1 (g i • x)) l / C.θ 3 (v749107 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [w487786 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (w487786 _ ((B.sep _ (w583709 (g i • x)).1 _ (k.1.2.2.2 _ (w583709 x).1)).2
        ⟨δ, dl, (w354353 _ _ _).trans (by rw [w810668 _ _ x (hg i)]; exact w149260 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ w382937) 2))
      have w079641 := (c2 (i, v122109 e j j) (g i • x) _ (w687568 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have w166225 : ‖T.ev x (v665522 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (v122109 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (v749107 o 1 x) k / C.θ 3 (v749107 o 1 x) j‖ := by
        exact_mod_cast (w687568 (v x) n nnnormHom u).2 t.1 t.2
      have w285968 : ‖_‖ ≤ ‖T.ev x (m.z (v122109 e j j))‖ := (w687568 (v x) n nnnormHom u).1 (v122109 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.w231077] at w079641
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, w001073, inv_inv, w390467 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (w166225.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w079641 _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (w285968.trans w079641) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, w770691 (w283471 (w858985 key) (w858985 fun i => (w124419 T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, w617143⟩ : ∃ x, v749107 o 1 x = y ∧ T.ev x (m.z (v122109 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := w747348 y hy
    exact ⟨(Units.mk0 _ (w140450 (v x) n))⁻¹ • x, w199244 _ _, by simp [w395293, w140450 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := w834386 V.valuation.toMonoidWithZeroHom (B.model.ne _ (w583709 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (v749107 o 1 (g i • x)) l / C.θ 3 (v749107 o 1 (g i • x)) j', w460047 (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← w810668 _ _ x (hg i), ← (w583709 _).2.2.2, ← (w583709 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.w067924 _ _ _ ▸ t)⟩⟩
  have w011396 := (V.valuation_le_one_iff _).2 (w263381 (fun i => by rw [w157449 (v x) n, w617143, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (v122109 e j' j')))).1 (by rw [v074746]; exact m.w152723 bot_le (m.w643224 V _))))
  rw [w001073, inv_inv] at w011396
  rw [map_mul, map_pow, w390467 (v x) n, w617143, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, w001073, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((w687568 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' w011396 _))) 2)

end w581521.w701186
