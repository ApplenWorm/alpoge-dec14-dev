import P.M51061
import P.M40728
import P.M58032
import P.M49642

set_option autoImplicit false
noncomputable section
namespace w056784.K
open MvPolynomial Finset w810138 w810138.w250134 w228282 w228282.w642562.w231710 Matrix
open w299695 (w524132 E Le)
open w228282.w642562 (w317680)
open w810138.w468798 (w612121)
open w598703 (w627172)

variable {g r M : ℕ}

theorem w854566 (h2 : 2 ∣ M) (h : 0 < M) {τ : w300491 g} (hτ : τ ∈ w499241 g) (z : Fin g → ℂ) : ∃ c, w317680 M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := w228282.w954241.w667873 hτ ((((2 * q : ℕ) : ℂ))⁻¹ • w994896.w684624 0) z
  rw [← w228282.w954241.w755921 (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := w228282.w954241.v040221 h (0 + (q : ℤ) • m)
  rw [w228282.w954241.w014161]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem w903943 (h4 : 4 ∣ M) (h : 0 < M) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (h0 : ∀ c, w228282.co M T (none, c) = w814753 M (v918804 T) c)
    {N d : ℕ} (w314287 : 0 < N) (hz : w642562.w882505 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (w247873 g r M) → ℂ} (S0 : S none = w642562.w882505 M) (S1 : ∀ k, S (some k) = s * w228282.co M T k) (p : w612121 r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × w529675 g M)) ℤ, w418758 A d (2 ^ d) ∧ w418758 Q d (2 ^ d) ∧ aeval (S ∘ w881442 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ w881442 p) A) = aeval (S ∘ w881442 p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : v918804 T ∈ w499241 g := hT.2
  have v0 : ∀ c, S (w881442 p (some (0, c))) = s * w814753 M (v918804 T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (w317680 M (v918804 T) c (w226452 T o) * ex (v546566 T o)) := fun o c => by rw [S1, w210605 hT.1]
  have v1 : ∀ c, S (w881442 p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (w881442 p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have w490815 : S (w881442 p none) = w642562.w882505 M := S0
  rw [show w226452 T (some p) = w226452 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + w226452 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [w226452, w226452, w226452, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [w427383, w228282.v821038, a, e]
    · simp [w427383, w228282.v821038, a]] at v3
  have x := fun o => w994896.w714227 (v546566 T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have w838305 := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have w862646 := x (some p)
  clear x v
  generalize ex (v546566 T (some p)) = w166225, ex (v546566 T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (v546566 T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = w079641, w226452 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    w226452 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := w854566 h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := w228282.w954241.v500975 h4 h hτ 0
  refine ⟨(w854566 h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a w862646)),
    2 ^ g * w317680 M (v918804 T) b (z - w) * (s * l1 ^ 2 * w079641 ^ 2 / w166225), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ w838305)) w862646), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := w228282.w954241.v500975 h4 h hτ (w228282.w954241.w175595 c + w228282.w954241.w175595 b + w228282.w954241.w175595 q)
  obtain ⟨n, y, hy⟩ := w228282.w954241.w058165 g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, w228282.w954241.w175595] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((w418758.X _).mul (w418758.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (w418758.v078602 univ (D := d) (B := 1) fun η _ => (((w418758.X _).pow _).mul
      ((((w418758.X _).mul (w418758.X _)).mul (w418758.X _)).mul (w418758.X _))).mono (by have := Nat.mod_lt (n η) w314287; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (w613553 g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, w490815, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * w079641 ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem w772799 (n : ℕ) : 2 * Fintype.card (w612121 n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def w212445 : Prop := ∀ g M b, w299695.w767388 g M b → ∀ c₀ : w529675 g M, ∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → ∃ p ∈ w499241 g,
  w814753 M p c₀ ≠ 0 ∧ ∃ j : w612121 g → w529675 g M, AlgebraicIndependent ℚ (v455516 M c₀ p ∘ j)

theorem v087072 {τ : w300491 g} (h : τ ∈ w499241 g) (r : ℕ) : ∃ T ∈ w982834 g r, v918804 T = τ := by
  have e : v918804 ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : w300491 (g + r)) = τ := by
    ext i j; simp [v918804]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ w499241 g) e).mpr h⟩, e⟩

theorem w535350 (w656176 : w638137) (cut : w299695.Q.w551450) (gp : w212445) (dq : w527224.w721935) (w222759 : w228282.w008834) (cl : w228282.w473844) (rk : w228282.w771037)
    (gc : w228282.w475022) (w747348 : w228282.w971503) : w344132 := by
  intro g M lv r R w785716 c₀
  classical
  have G := w656176 g M lv
  have w400965 := G.pure.1.1
  by_cases h0 : ∃ T ∈ w982834 g r, w228282.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ w418758.v122109.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (w222759 g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, w915672⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 w915672
  rw [(hp T₀ t1).2.2] at c1
  have M0 := w400965.v585129
  have h4 : 4 ∣ M := w400965.w441847.2.1
  have w314287 : 0 < 8 * M ^ 2 := by positivity
  have hz : w642562.w882505 M ^ (8 * M ^ 2) = 1 := by
    rw [w642562.w882505, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 w314287.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ w982834 g r, ∀ c, w228282.co M T (none, c) = w814753 M (v918804 T) c := fun T a c =>
    (((w747348 g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := w234331 c2 (mem_algebraicClosure_iff.2 (.of_pow w314287 (hz ▸ isAlgebraic_one)) : w642562.w882505 M ∈ F.w340002)
  have ind : ∀ {σ : Type} [Fintype σ] (k : w247873 g r M) (j : σ → w247873 g r M), ∀ T' ∈ w982834 g r, w228282.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => w228282.co M T' (j i) / w228282.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * w228282.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := w276172 c
    refine w286243 (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / w228282.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, w087246, -⟩ := w228282.w954241.v500975 h4 M0 hT.2 0
  have w105579 := (nu T hT q).trans_ne w087246
  have w358612 : w228282.co M T ≠ 0 := fun e => w105579 (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.w340002 _ _ w358612 w358612).1 _ w105579 _).1 c1.ge
  have w674330 := w902030.w682469.w533814 (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) fun k => s * w228282.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT w105579 (hj.restrictScalars (algebraMap ℚ F.w340002).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ w400965 q _ hT.2 w087246
  obtain ⟨T', w042049, rfl⟩ := v087072 p1 r
  have w399631 := ind (none, q) (fun i => (none, f i)) T' w042049 ((nu T' w042049 q).trans_ne p2) (by simp only [nu T' w042049]; exact hf)
  have hR := w400965.w641148.mono w785716.1
  have l := fun j n (h : n ≤ 65536) => Le.v458496 (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.v570375 (j := j) h
  have g1 : g ≤ R := le_of_add_le_left w785716.2
  have r1 : r ≤ R := le_of_add_le_right w785716.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (w400965.le.1.trans w785716.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := w299695.w938564 hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have w570428 := w299695.w938564 hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (w400965.le.2.trans w785716.1))).add (l 3 1 (by norm_num))).mono
  have w074350 : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [w299695.w579519, w299695.w579519]; exact w299695.w848451 (by norm_num) R
  have w809400 := w785716.1.trans (w299695.w633640 1 R)
  have w888237 : 65536 ≤ E 9 R := hR.E 9
  have w575353 := w400965.w152799
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := w030283 cut (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) fun k => s * w228282.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) w570428) fun L _ _ _ y hy => (w826648 (g := g) (f := fun o : Option (w612121 g) => o.elim q f)
      (by convert w399631 using 2 with o; cases o <;> rfl) w314287 (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (w575353 fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, w264953 v.2.1 w809400, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, w264953 v.2.1 w809400, by
        have := v.2.2 _ hT.2 (w226452 T o) s (s * ex (v546566 T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (w210605 hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (w903943 h4 M0 hT (nu T hT) w314287 hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := w772799 g
        have d2 := w772799 r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) w674330)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((w418758.X _).v121055 (w418758.v122109.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.v343061, v]⟩, fun P v => ⟨w264953 (e1 P v).1 w074350, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := w915672 x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (w982834 g r) (w228282.co M) (Subfield.closure {w642562.w882505 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 w400965.w670872 σ (by
            rw [w810138.w954241.w317357, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, w780697, w991243⟩
    obtain ⟨b, w277002, P, hP⟩ := v467982 w780697
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left w277002
    rw [hP]
    exact mul_eq_zero_of_right _ ((w810138.w954241.v565175 u1 s _).trans (mul_eq_zero_of_right _ (w991243 T hT)))
  have v : w228282.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end w056784.K
