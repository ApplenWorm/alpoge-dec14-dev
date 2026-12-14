import P.M31542
import P.M01580
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w546555
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w955610 (v818239)
open w901613.w885523 (w231743 w366016)
noncomputable section
variable {τ : Type}

theorem w096592 {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in w769829, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in w769829, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem w240254 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, w450000, w456038, w475049⟩ := w514124 (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [w011741, w011741, w456038, w456038, ← (w475049 r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ w450000]
theorem w460999 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (w240254 s) (w240254 s)⟩
theorem w165655 {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (w702372 : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (w942729 : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b w702372)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ w702372, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact w942729 _ _ ((it b x).1 hx)

namespace v623521
variable {δ : ℕ} (S : v623521 δ)
abbrev w427383 (n : ℕ) (y : τ → S.v760515) : τ → w687479 := v821038 n fun i => (y i : Q)
theorem w735891 (y : τ → S.v760515) (A : MvPolynomial τ S.v760515) :
    ∀ᶠ n in w769829, w460362 ((eval y A : S.v760515) : Q) n = eval (S.w427383 n y) (S.v888293 n A) := by
  rw [S.v063837]; exact S.w819413 _ A
theorem w492379 {y : τ → S.v760515} {A : MvPolynomial τ S.v760515} : eval y A = 0 ↔ ∀ᶠ n in w769829, eval (S.w427383 n y) (S.v888293 n A) = 0 := by
  rw [← S.v754373, ← S.v063837]; exact ZeroMemClass.coe_eq_zero.symm
theorem w310296 {y y' : τ → S.v760515} (h : ∀ᶠ n in w769829, S.w427383 n y = S.w427383 n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (w649216.2 (h.mono fun _ a => congrFun a i))
theorem w731168 {y : τ → S.v760515} (h : y ≠ 0) : ∀ᶠ n in w769829, S.w427383 n y ≠ 0 :=
  w937067 fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem w841697 [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.v760515, ∀ᶠ n in w769829, S.w427383 n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := w020240 fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.w546096 (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem w327076 {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.v760515} {G : ℕ → τ' → MvPolynomial τ w687479}
    (h : ∀ᶠ n in w769829, ∀ i, S.v888293 n (F i) = G n i) (t : τ → S.v760515) :
    ∀ᶠ n in w769829, S.w427383 n (fun i => eval t (F i)) = fun i => eval (S.w427383 n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.w735891 t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem w004541 {t t' : τ → S.v760515} (t0 : t ≠ 0) (h : ∀ᶠ n in w769829, ∃ c : w687479, S.w427383 n t' = c • S.w427383 n t) :
    ∃ c : S.v760515, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (w649216.2 (by
    filter_upwards [h, w256264 (t' l : Q) (t i), w256264 (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : w460362 (t' l : Q) n = c * w460362 (t l : Q) n := congrFun a l
    have v : w460362 (t' i : Q) n = c * w460362 (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem w245425 : ∀ᶠ n in w769829, ∀ x : v954643 (S.d n).K 1, v818239 ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (w955610.w466653 (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (w540021 _ x)
theorem w350050 [Fintype τ] {t : τ → S.v760515} (h : ∀ᶠ n in w769829, v818239 (S.w427383 n t) ≤ (S.d n).τ) :
    ∃ (c : S.v760515) (y : τ → S.v457408), t = c • S.v457408.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : w527224 (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.w989948).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (w503849 S.w989948).2 (k.v964276 S.w989948 l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem w164873 (j : ℤ) : ∀ᶠ n in w769829, S.w499190 n j < 3 * (S.d n).J := (S.w381502 j 1).mono fun n h => by omega
theorem w869957 (n j : ℕ) : S.w499190 n j = S.j₀ n + j := by simp only [w499190]; omega
theorem w863237 {j : ℤ} {z : w248617 → S.v760515} (h : z ∈ S.Y j) : ∀ᶠ n in w769829, ∃ x ∈ (S.d n).C.X (S.w499190 n j),
    S.w427383 n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.w427383 n (z ∘ .inl) = fun i => eval (S.w427383 n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.w427383 n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem v918387 (j : ℤ) (H : ℕ → w704041 w687479 1) (h : ∀ᶠ n in w769829, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in w769829, eval (S.w427383 n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := w096592 (p := fun n (x : v954643 (S.d n).K 1) => x ∈ (S.d n).C.X (S.w499190 n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.w164873 j, w399698 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (w023851.1 ((w611470 (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.w841697 fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.w499190 n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(w011741 _ _ _).symm, rfl]
  · rw [show S.w427383 n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem w283685 (w448229 : w157879) (u : S.w560785) : w007618 (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.v918387 0 (fun n => bind₁ (S.ι n 0) (S.v888293 n G)) (by
    filter_upwards [S.w222085 g.1, u.eventually_gt_atTop G.totalDegree, S.w164873 0, w399698 G.totalDegree] with n a b c d
    obtain ⟨w456038, w475049⟩ := w042895.w647353 (S.w812942 g.2 n) a
    have p := S.v780494 n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.w812942 g.2 n).aeval _ p.hom.1⟩
    rw [← w475049, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((w448229 _ _ _ _ p).1 _ w456038).1 z) a)
  refine ⟨z, a, fun e => ((S.w492379.1 e).and ((S.w863237 a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [w979088, ← y, x]
theorem w211990 (j : ℤ) (G : w704041 S.v760515 1) (g : w042895 G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.v918387 j (fun n => S.v888293 n G) (((S.w222085 g.1).and (w399698 G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).v207317), S.w812942 g.2 n⟩)
  exact ⟨z, a, fun e => ((S.w492379.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem v477196 (j : ℤ) {b : ℕ} (h : ∀ᶠ n in w769829, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → w704041 S.v760515 1) (q : w704041 S.v760515 2),
    (m ≤ b ∧ w682678 m ι q) ∧ (∀ᶠ n in w769829, ∀ i, S.v888293 n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in w769829, S.v888293 n q = map (S.d n).σ ((S.d n).C.C (S.w499190 n j)).q := by
  obtain ⟨m, w841755, hm⟩ := w046667 h
  choose ι hι using fun i => S.w721058 (fun n => ((S.d n).C.C (S.w499190 n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.w721058 (fun n => ((S.d n).C.C (S.w499190 n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in w769829, ∀ i, S.v888293 n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨w841755, ⟨fun i => S.w896577 ((hι.and hm).mono fun n a => ?_), S.w896577 ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, w460999 (algebraMap S.v760515 Q) (w724887.2 (hq.mono fun n a => ?_)), S.w831261.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.v780494 n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.v780494 n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.w731168 t0).and (hι.and (eventually_all.2 fun i => S.w492379.1 (z i)))).exists
    exact a ((S.v780494 n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.v888293 n q)
    rw [a]; exact (S.v780494 n j).prime
  · filter_upwards [hι, hq, S.w778476 ι q] with n a c d
    rw [d, _root_.funext a, c, (S.v780494 n j).on, v888293, map_zero, w409565]

theorem v054334 (j : ℤ) : ∃ (φ φ' : E291425.v838904 S.v760515 1) (r : S.v760515), (∀ i, w231743 S.v457408 (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in w769829, ∀ i, S.v888293 n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.w499190 n j)).F i) := by
  have st := (S.w164873 j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := w046667 (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.v780494 n j).v585129)
  obtain ⟨φ, -, hφ⟩ := S.w242012 e0 he fun n => (S.d n).C.φ (S.w499190 n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : v838904 S.v760515 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.w585018 x0 (_root_.funext h)⟩, rfl⟩
  have g : v893965 (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (v954643 S.v760515 1)) := w023851.2 fun G m a _ c => by_contra fun z =>
    (S.w211990 j G (w042895.w647353 a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, w575353, hr⟩ := ψ.v478784 S.v457408.subtype (X := {x | ∃ (c : S.v760515) (y : v954643 S.v457408 1),
      ψ.v089970 (S.v457408.subtype ∘ x) = c • S.v457408.subtype ∘ y}) ((w611470 S.v457408.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in w769829, S.w427383 n (z ∘ .inr) ≠ 0 ∧ v818239 (S.w427383 n (z ∘ .inr)) ≤ (S.d n).τ ∧
        v818239 (S.w427383 n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.w863237 hz, S.w164873 j, st, S.w245425, S.w327076 hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 w560602 w531508 w142267
      obtain ⟨c, c0, hc⟩ := w560602.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [w142267, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (w531508 x).trans_le lo.2, ?_⟩
      exact ((congrArg v818239 (v838904.v252849 _ (S.d n).σ x)).trans ((w531508 _).trans (w406690 _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.w350050 (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.w350050 (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (w208315 (K := w687479))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have w694113 : S.v457408.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [w694113, v838904.w744018, mul_smul, ← e2]; rfl⟩, w694113⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.w721993 y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left w575353⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : E291425.v838904 S.v760515 2} (hf : S.w031860 f)
include hf
theorem w031860.v791119 (j : ℕ) {ι ι' : Fin 3 → w704041 S.v760515 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in w769829, ∀ i, S.v888293 n (ι i) = S.ι n j i) (h' : ∀ᶠ n in w769829, ∀ i, S.v888293 n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : E291425.v838904 S.v760515 1, (∀ i, w231743 S.v457408 (φ.F i)) ∧ ∃ c : S.v760515, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.v054334 j
  obtain ⟨c, hc⟩ := w096592 ((S.w164873 j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.w841697 fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.w831261.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.w778476 φ.F (ι' i), S.w454079 (C (γ ())) (bind₁ ι (f.F i)),
      S.w663663 (τ := Fin (1 + 1)) (γ ()), S.w778476 ι (f.F i)] with n w747348 w583709 w462446 w810668 w623347 w355749 w331617 w709898 w069654 w976532
    have := congrArg (map (S.d n).σ) (w810668 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [w331617, w709898, w069654, w976532, _root_.funext w747348, w583709, _root_.funext w462446, w355749, show w460362 (γ () : Q) n = (S.d n).σ (c n) from congrFun w623347 (),
      v623521.ι, show S.w499190 n (j + 1 : ℕ) = S.w499190 n j + 1 by rw [w869957, w869957, add_assoc]]
    exact this)
  rw [E291425.v838904.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact E291425.w399216 (hm i) (C r) φ.F
theorem w031860.w336717 {l : ℕ} {Z : Finset (w704041 S.v760515 2)} (w702372 : 0 < l) (ne : Z.Nonempty) (w357546 : ∀ G ∈ Z, w042895 G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).v987712 y) G = 0) : ∀ᶠ n in w769829, ∀ x,
      (∀ G ∈ Z, eval x (S.v888293 n G) = 0) → w767836 (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, w586492⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, w042895 H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) w042895 (fun _ _ => w042895.mul)
      (w042895.w647353 (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).w047498 (w357546 _ w586492)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.v760515) G, eval y ((f.pow l).pull G) = eval ((f.pow l).v987712 y) G := fun y G => (f.pow l).w506261 y G
  filter_upwards [S.w222085 h1.1, w399698 H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => w847460.1 (_root_.map_dvd (map (algebraMap S.v760515 Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.v105279 (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.v105279 (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n w747348 w583709 w462446 w810668 w623347 w355749 w331617 x hx g
  refine g ⟨_, _, w747348, S.w812942 h1.2 n, w583709, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := w165655 (Z := fun y => ∀ G ∈ Z, eval y (S.v888293 n G) = 0) w702372
    (fun y => ⟨fun h G s => (w462446 G s y).symm.trans (w355749 G s y h), fun h G s => w331617 G s y
      (Finset.forall_mem_image.2 fun G' s' => (w462446 G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [v565175 (S.w812942 (w357546 G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := v565175 (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((w810668 r (Finset.mem_range.2 r1) y).trans (r2 _ w586492)).symm.dvd.trans
    (_root_.map_dvd (eval y) (w623347 r (Finset.mem_range.2 r1))))
theorem w031860.v122109 (j : ℤ) {ι : Fin 3 → w704041 S.v760515 1} (h : ∀ᶠ n in w769829, ∀ i, S.v888293 n (ι i) = S.ι n j i) : One f ι := by
  intro l Z w702372 ne w357546 inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.v760515, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in w769829,
      w767836 (S.d n).f (S.d n).σ n (((S.d n).C.C (S.w499190 n j)).v749107 (S.w427383 n t)) := fun t z => by
    filter_upwards [hf.w336717 w702372 ne w357546 inv, S.w327076 h t, (eventually_all_finset Z).2 fun G s => S.w492379.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.w971033]
    exact a _ c
  refine S.w004541 t0 ?_
  filter_upwards [S.w164873 j, S.w731168 t0, S.w731168 t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end v623521

theorem w285670 : w021928 := fun w448229 fx δ S f hf => by
  refine ⟨S.w283685 w448229, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.v477196 j (b := δ * b) (((S.w247121 j).and (w709680 hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [v623521.m, show S.w499190 n 0 = S.j₀ n from S.w869957 n 0] at this
    rw [v623521.m, S.w869957]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ w747348 w583709 using fun j => hf.v791119 j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (w583709 j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, w747348, fun i j d => ?_, fun j => hf.v122109 j (a2 j),
    fun j => ⟨fun z hz => S.w310296 ?_, S.w211990 j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, w915672⟩, w905775, w383179⟩ := ((w847460.1 (_root_.map_dvd (map (algebraMap S.v760515 Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.w164873 i).and (S.w164873 j)))).exists
    have := (S.d n).C.ne _ w905775.le _ w383179.le (w240254 (S.d n).σ (by rw [← c2, ← w915672]; exact c1))
    rw [S.w869957, S.w869957] at this
    omega
  · filter_upwards [S.w863237 hz, S.w327076 (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end w901613.w546555
