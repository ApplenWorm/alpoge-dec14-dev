import P.M14025
import P.M11868
import P.M99711
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial w018216
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def v505362 (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : w247009 K de) (T : Finset (Option K)), (∀ x ∈ T, w561505 f x) → T.card ≤ B
omit [NumberField K] in
theorem w043498 {de B : ℕ} (pp : v505362 K de B) (f : w247009 K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.v089970 (w752720 x) = c • w752720 x') (V : Finset (w702044 K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (w752720 x) F = 0 → aeval (up (w752720 x)) F = 0 := fun F s =>
      (w440942 (Algebra.ofId K (w702044 K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.w458269 (up (w752720 x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.v089970^[n] (w752720 x) = s • w752720 (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨w399216 f.w408736 s _, w399216 f.w139859 s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem w913346 (P : w300491 k 2) (O : w877358 k P.Φ) : ∃ x, w014574 O x :=
  let ⟨_, h⟩ := w060626 {O}
  (v798554 P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem w636218 (P : w300491 k 2) (O : w877358 k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < w344779 k P.Φ) : ∃ a, w799124 O a ∧ O.v121985 a = -l :=
  let ⟨_, hx⟩ := w913346 P O
  by_contra fun n => (w938749 hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def w105562 (P : w300491 k 2) : Prop := ∀ (O : w877358 k P.Φ) a, w799124 O a → O.v121985 a ≠ -1
theorem w871555 {P : w300491 k 2} (h : ¬ w105562 P) : w344779 k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (w982142 ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem w496090 {P : w300491 k 2} (h : ¬ w105562 P) (O : w877358 k P.Φ) : ∃ x, w014574 O x ∧ O.v121985 x = -1 :=
  let ⟨a, r, e⟩ := w636218 P O 1 (by rw [w871555 h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem w736176 {P : w300491 k 2} (h : ¬ w105562 P) {v₀ v₁ : w877358 k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, w014574 v₁ u ∧ v₁.v121985 u = -1 ∧
    v₀.v121985 u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.v121985 u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := w496090 h v₁
  obtain ⟨c, hc⟩ := v₀.w280025 (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.v121055 c
  obtain ⟨T, t1, t2⟩ := w881394 (k := k) (x - algebraMap k _ c)
  rw [v₀.v364476 a0] at hc
  rw [a1.reg.w445574, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((w016844 v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem w495215 {P : w300491 k 2} (n : w105562 P) {O : w877358 k P.Φ} {x y : P.Φ} {p q r : k} (hx : w014574 O x) (h2 : O.v121985 x = -2)
    (h3 : O.v121985 y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (w617143 : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun w020316 => by
  have w253539 : y ≠ 0 := fun e => by simp [e] at h3
  have w970999 := congrArg (algebraMap k P.Φ) w617143
  have w749787 := congrArg (algebraMap k P.Φ) w020316
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at w970999 w749787
  obtain ⟨-, w468464, w214124⟩ := hx.v121055 a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 w214124)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + w970999 + (x - algebraMap k P.Φ a) * w749787
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (w016844 u le_rfl).2 ?_) (by rw [O.w620740 w253539 w214124]; omega)
  have := (w016844 u le_rfl).1 ((hx.v121055 (-p - 2 * a)).1.reg u hu)
  rw [← id, u.v182947] at this
  omega
theorem w737929 {Φ : Type} [Field Φ] [Algebra k Φ] [w030724 k Φ] {a b : Φ} (O : w877358 k Φ) (a0 : a ≠ 0) (w277002 : b ≠ 0)
    (h : ∀ v, v ≠ O → v.v121985 a = v.v121985 b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : w799124 O (a / b) := fun v w573381 => (w016844 v le_rfl).2 (by rw [v.w620740 a0 w277002, h v w573381, sub_self])
  have h2 := w799124.le (O := O) (a := b / a) fun v w573381 => (w016844 v le_rfl).2 (by rw [v.w620740 w277002 a0, h v w573381, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.w620740 w277002 a0] at h2; rw [O.w620740 a0 w277002]; omega)
  exact ⟨c, fun s => div_ne_zero a0 w277002 (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ w277002]⟩
end

variable {P P' : w300491 (w702044 K) 2} {f : E291425.v838904 (w702044 K) 2}
theorem v050344.v675756 {O : w877358 (w702044 K) P.Φ} (hO : v050344 P O) {σ : w702044 K ≃ₐ[K] w702044 K} {τ : P.Φ →+* P.Φ} (t : w534253 P σ τ) {y : P.Φ}
    (h : w799124 O y) : w799124 O (τ y) := fun v w573381 => h (t.v132842 v) fun e => w573381 (w877358.v561332 fun u hu => by
  obtain ⟨u, rfl⟩ := t.v403300 u
  rw [hO.v494659 t, ← e]
  exact hu)

theorem w235617 (d : w673381 P') (n' : w105562 P') {O : w877358 (w702044 K) P'.Φ} {x y : P'.Φ} {p q r : w702044 K} (w196036 : v050344 P' O)
    (hx : v405338 P' O x) (h2 : O.v121985 x = -2) (hy : w799124 O y) (h3 : O.v121985 y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : w702044 K ≃ₐ[K] w702044 K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have w253539 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have w456038 : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at w456038
  have w475049 : O.w961495 (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.w271392 x).smul q').add ((O.w133803 r').mono (by omega))
  have w303567 : p' ≠ 0 → O.v121985 ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.v232594 ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.w621130, O.v182947, h2] at s1
    rw [w456038, (w708260 (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (w475049.mono (by omega))).2]
    omega
  have w824431 : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : w799124 O (τ y - y) := fun v w573381 => (w196036.v675756 t hy v w573381).v121055 (hy v w573381)
    have r2 : w799124 O (τ y + y) := fun v w573381 => (w196036.v675756 t hy v w573381).add (hy v w573381)
    have w586492 : O.w961495 y (-3) := h3 ▸ O.w271392 y
    have g1 := (w016844 O (by omega)).1 (((w196036.v494659 t _ _).2 w586492).v121055 w586492)
    have g2 := (w016844 O (by omega)).1 (((w196036.v494659 t _ _).2 w586492).add w586492)
    have w731638 : ¬ (O.w961495 (τ y - y) (-2) ∧ O.w961495 (τ y + y) (-2)) := fun z => by
      have w617143 := (z.2.v121055 z.1).smul (2 : w702044 K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (w702044 K), inv_smul_smul₀ two_ne_zero, O.v364476 w253539] at w617143
      omega
    rw [w016844 O (by omega), w016844 O (by omega)] at w731638
    have w969539 := O.v232594 (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at w456038
      rw [← w456038, O.v364476 s] at w475049
      omega
    · have := w303567 z
      omega
  have w353047 : p' = 0 := by_contra fun s => by simpa [w824431] using w303567 s
  rw [w824431, w353047, map_zero, zero_mul, zero_add] at w456038
  have w629055 : q' = 0 := by_contra fun s => by simpa [← w456038] using (hx.1.w255389 s r').1.neg
  exact ⟨w353047, w629055, by simpa [w629055] using w456038.symm⟩

theorem w295970 (p q r : K) (h : ∀ a : w702044 K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : w247009 K 4, ψ.v089970 ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.v089970 ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [w247009.v089970], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : w702044 K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (w702044 K) p + 2 * a) * z.2)))
  · simp only [w247009.v089970, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem w205172 {B : ℕ} (pp : v505362 K 4 B) (o : Over f P' P) (d : w673381 P') (n' : w105562 P') (n : w105562 P)
    (hχ : 0 ≤ w344779 (w702044 K) P'.Φ) (w : w877358 (w702044 K) P.Φ) (S : Finset (w877358 (w702044 K) P'.Φ))
    (hS : ∀ v ∈ S, v050344 P' v ∧ v163401 o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra w641148
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨w196036, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, w838305⟩ := w636218 P' O 2 (by omega)
  obtain ⟨y₀, w223984, y2⟩ := w636218 P' O 3 (by omega)
  obtain ⟨x, hx, w862646⟩ := w059339 w196036 ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ w838305.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v w573381 => (hS v (Finset.mem_of_mem_erase w573381)).1
  have h2 : O.v121985 x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := w427570 hx.1 h2 w223984 y2
  have fx := w235617 d n' w196036 hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, w087246, w105579⟩ := w295970 p q r (w495215 n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := w913346 P (v163401 o.φ O)
  obtain ⟨V, w844658, w486047⟩ := hx.1.v896483 w862646 (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, w427552⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, v163401 o.φ v = v163401 o.φ O ∧ w820043 v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, v163401 o.φ v = v163401 o.φ O ∧ w820043 v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((w178913 o.φ (v163401 o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | w820043 v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (w702044 K)).injective
          (w820043.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine w844658.not_ge (w043498 pp ψ ((w427552.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, w087246.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (w105579 a).trans (by simp [c0, w752720])⟩
    have w905775 := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', w456038, w475049, w303567, w824431, w353047, w629055⟩ := v863677 n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (w702044 K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have w839076 := w827411 o.φ w456038 (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm w303567 w824431
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ w905775]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (w702044 K)) hb
      have s0 := (map_ne_zero (algebraMap K (w702044 K))).2 w905775
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (w629055.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, w839076.trans hv', w353047⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (w105579 a).trans ?_⟩
    rw [← hb]
    simp [w752720]
    ring
  · obtain ⟨v, w573381, s⟩ := w486047 c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase w573381)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem w456399 {B : ℕ} (pp : v505362 K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (w702044 K)) F) (o : Over f P' P)
    (d' : w673381 P') (d : w673381 P) (n' : ¬ w105562 P') (n : ¬ w105562 P) {v₀ v₁ : w877358 (w702044 K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, v163401 o.φ v = v163401 o.φ v₀ → v = v₀) (h₁ : ∀ v, v163401 o.φ v = v163401 o.φ v₁ → v = v₁) (w : w877358 (w702044 K) P.Φ)
    (S : Finset (w877358 (w702044 K) P'.Φ)) (hS : ∀ v ∈ S, v050344 P' v ∧ v163401 o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra w641148
  have off : ∀ {s}, (∀ v, v163401 o.φ v = v163401 o.φ s → v = s) → s ∉ S ∧ v498322 o.φ s = v857391 o.φ := fun {s} h =>
    ⟨fun hs => w641148 ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← w104825 o.φ (v163401 o.φ s), Finset.sum_eq_single_of_mem s (w324934.2 rfl)
        fun v w573381 e => absurd (h v (w324934.1 w573381)) e]⟩
  have e2 : 2 ≤ v857391 o.φ := by
    have a := Finset.card_le_card (show S ⊆ v288850 o.φ w from fun v w573381 => w324934.2 (hS v w573381).2)
    have b := Finset.card_nsmul_le_sum (v288850 o.φ w) (v498322 o.φ) 1 fun v _ => w744465 _ v
    rw [w104825, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → v498322 o.φ v = 1 := fun v a b => by
    have s := w145569 o.φ {v, v₀, v₁}
    have := w744465 o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, w871555 n, w871555 n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v w573381 => ne_of_mem_of_not_mem (a := v) w573381 (off h₀).1
  have n1 := fun v w573381 => ne_of_mem_of_not_mem (a := v) w573381 (off h₁).1
  obtain ⟨u, u1, w780697, w991243, u4, w801816⟩ : ∃ u, w014574 v₁ u ∧ v₁.v121985 u = -1 ∧ v₀.v121985 u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.v121985 u = 0) ∧ w820043 O u 1 := by
    obtain ⟨u, u1, w780697, w991243, u4⟩ := w736176 n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at w780697
    obtain ⟨c, hc : w820043 O u c⟩ := O.w280025 (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, w558381, O.v364476 u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : w877358 (w702044 K) P'.Φ, v.v121985 (algebraMap _ _ c⁻¹ * u) = v.v121985 u := fun v => by
      rw [v.v232594 ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.w621130, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.w255389 (inv_ne_zero c0) 0).1, (s _).trans w780697,
      (s _).trans w991243, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (w688498 O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at w780697
  obtain ⟨z, w617143, w020316, w209388, w574720⟩ := w736176 n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := w737929 v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at w020316 : o.φ z ≠ 0)
    (pow_ne_zero (v857391 o.φ) u0) fun v b => by
      rw [w732177, v.v182947]
      by_cases a : v = v₀
      · rw [a, w209388, w991243, (off h₀).2]
      · rw [w574720 _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have w022064 : ∀ v ∈ S, ∀ ζ, w820043 v u ζ → ζ ^ v857391 o.φ = 1 := fun v w573381 ζ s => by
    have a := (w688498 O c).mul (w801816.pow (v857391 o.φ))
    rw [← hc, w820043, ← o.φ.commutes, ← map_sub, w774954, (hS O hO).2, ← (hS v w573381).2, ← w774954, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((w688498 v c).mul (s.pow _)).eq a)
  have w733344 : ∀ σ τ', w534253 P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.v121985 (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.v403300 (v163401 o.φ v).w405995
      have s1 : v.v121985 (τ' (o.φ s)) = _ := w732177 o.φ (t'.v132842 v) s
      rw [v473848 hf o t' t, hs, w732177, un v a b, w877358.w732602] at s1
      have s2 : v498322 o.φ (t'.v132842 v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.v132842 v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : w820043 O (τ' u) 1 := by
      have s := ((hS O hO).1.v494659 t' _ _).2 w801816
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, w820043 O s 1 → w820043 O s' 1 → v₀.v121985 s = v₀.v121985 s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.v121985 s = v.v121985 s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := w737929 v₁ (p.v791575 one_ne_zero).1 (p'.v791575 one_ne_zero).1 fun v w573381 =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e w573381
      have := (e ▸ p).eq ((w688498 O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : w820043 O 1 1 := by simp [w820043]
    by_cases x₀ : t'.v132842 v₀ = v₀
    · exact .inl (one b w801816 (congrArg (w877358.v121985 · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.v132842 v₀ = v₁
    · refine .inr (one (by simpa using b.mul w801816) e1 ?_ fun v p q => by rw [v.v232594 t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.v232594 t0 u0, show v₀.v121985 (τ' u) = _ from congrArg (w877358.v121985 · u) x₁, w780697, w991243]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.v976526.symm) fun v p q => (a v p q).trans v.v976526.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at w780697
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : w247009 K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, w844658, w486047⟩ := u1.v896483 (m := 1) w780697.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : w702044 K}, ζ ^ v857391 o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (w470525 o.φ).ne'] at s
  have w105420 : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := w486047 ζ h; z0 (w022064 v a ζ b)
  refine w844658.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (w043498 pp ψ
      (A := some '' (algebraMap K (w702044 K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ v857391 o.φ = 1})))
      (((((Polynomial.nthRootsFinset (v857391 o.φ) (1 : w702044 K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (w470525 o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (w105420 ζ h) - mul_inv_cancel₀ (w105420 ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, w247009.v089970, w752720, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, w573381, s : w820043 v u ζ⟩ := w486047 ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v w573381).1.v494659 t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases w733344 σ τ t with q | q
      · rw [q] at s1
        rw [w820043.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((w820043.mul s1 s).eq (by simp [q, w820043])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, w022064 v w573381 ζ s, e.symm⟩, rfl⟩, e⟩

end
end w901613.C
