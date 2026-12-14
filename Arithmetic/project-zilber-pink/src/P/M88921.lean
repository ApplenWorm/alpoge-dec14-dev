import P.M96293

set_option autoImplicit false
noncomputable section
namespace w581521.v132643.B
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.w701186
open w581521.w934757 (w176056)
open w581521.v974137.T (inv_mem')
open w933418 (w940399 v159054 w277309 v083616 v921748 w151962 w605271 w488775 w467740 v836415)
variable {T : w534253} {D D' : w063846} {o : w057085 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.v410370} {m : T.w558391} {x x' : T.X}
  {γ : w473129 D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : v921748 p} {i : Fin (C.r 3)} {y y' : w295602 D'.n ℝ} {F : w295602 D'.n ℝ → ℂ}

theorem w972854 {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (v387606 S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), w176056 h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem w770591 (k : γ ∈ D'.w499190 (N * p ^ j)) : γ ∈ v836415 v D' N j := ⟨w234091.w912113 (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using w751940 k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show v083616 (w277309 γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem w566976 {i'} (c : w151962 v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : w151962 v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (w004220 u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem w974903 (p0 : 0 < N) (t : 3 ∣ N) (w236842 : w488775 v C N i F) (k : γ ∈ D'.w499190 N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (v089970 γ y) = F y := by
  have q' : v089970 γ y ∈ D'.X := w149260 γ y ▸ (w508714 k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, w575353, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, w234091.w912113 t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := w236842.2 y q n
  have := f _ q' (by simp [e', w575353, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, w176056 a, w176056 b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem w807546 (N) : ∃ A, w816164 o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.w499190 N, α * o.mat g = w277309 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, w173432 b d⟩⟩, 1, one_mem _, w560915⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, w762691 b⟩⟩, fun _ => Iff.rfl⟩
def w463245 (S : Set (w473129 D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = w277309 γ.1 * α
variable (C)
def w385834 : Prop := ∀ N A, 0 < N → 3 ∣ N → w816164 o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.v593690 (w + 1) (b I) ∧ b I ∈ T.v062926 A) ∧ (∀ x, w772616 (fun I => T.ev x (b I)) (C.θ N (v749107 o α x))) ∧
    ∀ j, ∀ f ∈ T.v062926 A, T.v593690 ((w + 1) * j) f → ∃ P : MvPolynomial _ w340002, P.IsHomogeneous j ∧ f = aeval b P
structure w145145 (m : T.w558391) (v : v921748 p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, w940399 D D' d α
  w456816 : w385834 o α C
  w113447 : v169275.w161820 m v.V p
  dg : ∀ I, T.v593690 (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, w772616 (fun I => T.ev x (b I)) (C.θ 3 (v749107 o α x))
  un : ∀ x, m.w300491 v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  w583643 : ∀ x, (∃ t : ℂˣ, m.w300491 v.V (t • x)) ↔ w605271 v C (v749107 o α x)
variable {o α C}
theorem w227643 (l : w816164 o α N A) : w463245 o α (v836415 v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => w770591 (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : w940399 D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem w597279 (w456816 : w968467) : w385834 o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := w456816 T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ w964983.P.w350410)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem w759521 (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.w300491 V (t • x)) ↔ ∃ j, v749107 o α x ∈ D'.X ∧ C.θ M (v749107 o α x) j ≠ 0 ∧
    (∀ l, C.θ M (v749107 o α x) l / C.θ M (v749107 o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (v749107 o α x) l / C.θ M (v749107 o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.w644741
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← w199244 t x]
    obtain ⟨j, n, u⟩ := w834386 V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (w296547 (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (w074953.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, w296547 h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (w227920 (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (w957699 (u' _) (prod_mem fun _ _ => u' _) (w957699 (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((w227920 (v x)).v164908 j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (v749107 o α x) (I l) / C.θ M (v749107 o α x) j := fun I => by
      rw [w395293, (w227920 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, w074953.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem w065231 (w456816 : w968467) (h : w940399 D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : v921748 p), v169275.w161820 m v.V p →
    w145145 o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.w644741
  ⟨a, e, fun _ v w113447 => ⟨⟨d, h⟩, w597279 h three_pos dvd_rfl is w456816, w113447, fun _ => ⟨m.w617143 _, m.w643224 _ _⟩, fun x => w227920 (q x),
    fun _ k => e.symm.surjective.exists.1 (w663301 k), w759521 h three_pos dvd_rfl is v.V⟩⟩
namespace w145145
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : w145145 o α C m v w b)
include c
theorem w126508 (k : m.w300491 v.V x) (q : w151962 v C i (v749107 o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (w957699 (m.w321603 k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem w512543 (k : m.w300491 v.V x) : ∃ i, w151962 v C i (v749107 o α x) := (c.w583643 x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem w730079 (k : m.w300491 v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : w151962 v C i (v749107 o α x) := by
  obtain ⟨l, q⟩ := c.w512543 k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.w126508 k q, one_mul, Fin.prod_const, map_pow] at this
  exact w566976 q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem w901199 (q : w151962 v C i y) : ∃ x, v749107 o α x = y ∧ m.w300491 v.V x :=
  let ⟨x, e⟩ := w814263 c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.w583643 x).2 ⟨i, e ▸ q⟩
  ⟨_, (w199244 t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem w083270 (l : w816164 o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.v593690 ((w + 1) * n) f) :
    ∃ F, w488775 v C N i F ∧ ∀ x, F (v749107 o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := v749107 o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := w919231 h q
    simp only [w192080 dg, w192080 (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.w901199 q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (w263381 r.1 k) (pow_mem (inv_mem' _ (c.w126508 r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.w456816 N A p0 t0 l
  have u : b (fun _ => i) ∈ w409063 A := (m.w708764.1 (m.w152723 le (c.dg _).2)).1
  obtain ⟨P, w674330, w399631⟩ := fl ((w + 1) * n) _ ((w409063 A).mul_mem (m.w708764.1 k).1 (pow_mem u (n * w'))) (by
    convert w288762 dg (w524589 (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, w630743, w367541⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert w288762 (w524589 (c.dg _).1 _) (w524589 (c.dg _).1 _) using 1; ring)
  obtain ⟨P', w514551, w532452⟩ := w972854 ℂ w674330
  obtain ⟨Q', w030712, w437510⟩ := w972854 ℂ w630743
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := w814263 h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).v164908 i).2 z)
    have w760360 := w532452 _ s _ hs
    have w908106 := w437510 _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at w760360 w908106
    rw [← w399631, map_mul] at w760360
    rw [← w367541, map_mul, map_pow] at w908106
    refine ⟨left_ne_zero_of_mul (w908106 ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← w760360, ← w908106, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', w514551, w030712, (this y q z).1, fun y q z => (this y q z).2⟩
theorem v688623 (w236842 : w488775 v C N i F) {S} (l : w463245 o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (v089970 γ y) = F y) :
    w523590 m v.V A (b fun _ => i) fun x => F (v749107 o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.w456816 N _ p0 t0 (w807546 o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [w199244], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (w698027 r x)).trans (inv γ q _ (w296547 h x) (((c.vr x).v164908 i).1 z)),
    fun x k u => w236842.1 _ (c.w730079 k u)⟩
  obtain ⟨n, P, Q, w674330, w399631, w514551, w532452⟩ := w236842.2 _ (w296547 h x) (((c.vr x).v164908 i).1 z)
  obtain ⟨l, w702372⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (w296547 (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (v749107 o α x)) P * (s x * C.θ N (v749107 o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← w176056 k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q w399631).trans_ne (mul_ne_zero w514551 (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ w702372)))), fun x z =>
    Eq.trans (by rw [e x Q w399631, ← mul_assoc, w532452 _ (w296547 h x) (((c.vr x).v164908 i).1 z)]) (e x P w674330).symm⟩
variable (w208129 : w329567) (l : w463245 o α (v836415 v D' N j) A) (le : A ≤ m.Γ) (w368920 : m.w862183 v.V A)
include l
omit t0 in
theorem v121055 : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, w816164 o α (N * p ^ j) B :=
  let ⟨B, q⟩ := w807546 o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.w113447.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left w770591)
  ⟨z, (T.up B (w098829 c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem w151568 (k : m.w300491 v.V x) (k' : m.w300491 v.V x') (q : w467740 v C N j (v749107 o α x) (v749107 o α x')) : ∃ s s' : ℂˣ, m.w217210 v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.v121055 p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.v593690 ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ w779472 v.V := fun n f t dg => by
    obtain ⟨F, w236842, e⟩ := c.w083270 (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.w708764.2 ⟨fun g a => (m.w708764.1 t).1 g (s a), (m.w708764.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨w236842.1 _ c1, w236842.1 _ c2, q F w236842 fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := w814263 c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← w698027 r, e, e, w952881 (m.w708764.1 t).1 ((l g).2 ⟨γ, a, r⟩), w952881 (m.w887954 (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := w663301 k
  have z := m.w152723 (V := v.V) le (m.w643224 _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ w524589 (m.w617143 n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.w126508 k' c2] using w139877 g (by simp [u, c.w126508 k c1]))
  refine ⟨(Units.mk0 _ (w004220 u))⁻¹, (Units.mk0 _ (w004220 u'))⁻¹, w463670 (k.v791575 (by simp [u])) (k'.v791575 (by simp [u'])) fun e f t dg =>
    w987041 (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.w126508 k c1]) ?_⟩
  have := w004220 u
  have := w004220 u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert w288762 dg (w524589 (m.w617143 n) _) using 1; ring) using 2 <;>
    simp only [w192080 dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include w208129 w368920
theorem w679049 (k : m.w217210 v.V A x x') : w467740 v C N j (v749107 o α x) (v749107 o α x') :=
  let ⟨i, q⟩ := c.w512543 k.1; let ⟨p1, op, _⟩ := c.v121055 p0 l
  ⟨i, q, c.w730079 k.2.1 (w139877 (w811219 k (m.w152723 le (c.dg _).2)) (c.w126508 k.1 q)), fun _ w236842 inv =>
    (w702362 w208129 ⟨c.w113447, op, le, w368920⟩ (c.v688623 p1 (t0.mul_right _) w236842 l inv) k.1 (c.w126508 k.1 q) k).2.2⟩
theorem w497300 (x x') : w467740 v C N j (v749107 o α x) (v749107 o α x') ↔ ∃ s s' : ℂˣ, m.w217210 v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => w199244 s x ▸ w199244 s' x' ▸ c.w679049 p0 t0 w208129 l le w368920 k⟩
  obtain ⟨t, k⟩ := (c.w583643 x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.w583643 x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.w151568 p0 t0 l le k k' (by rwa [w199244, w199244])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end w145145
theorem w611582 (l₀ : w816164 o α M m.Γ) (t : M ∣ N) (l : w463245 o α (v836415 v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => w234091.w912113 t q.1)
theorem w992351 (w456816 : w968467) (w208129 : w329567) : w188027 := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ w113447 p0 t0 l w368920 =>
  let ⟨_, _, c⟩ := w065231 w456816 h is
  (c p v w113447).w497300 p0 t0 w208129 (w227643 l) (w611582 is.w499190 t0 (w227643 (v := v) l)) w368920

end w581521.v132643.B
