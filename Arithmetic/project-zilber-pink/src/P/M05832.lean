import P.M71544
import P.M95820
import P.M15518
import P.M78420

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w624951.Q
open Matrix Complex w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H w581521.w624951.P
open w581521.L (w764984 w926741 w229411)
open w581521.w234091 (v778588 w776185)
open w581521.w234091.w801962 (w636601)
open w581521.v783488.w505966 (w683382)
variable {D : w063846} {α β : w427199 D.n ℚ}

theorem w823828 (h : D.v463352 D α) : IsUnit α.det := Ne.isUnit fun z =>
  (w425014 h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem w971319 (u : IsUnit α.det) (h : L.w954675 D.L α) (m : ∀ y ∈ D.X, v481252 D α y ∈ D.X) : D.v463352 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem w764554 (h : D.v463352 D α) (y : w295602 D.n ℝ) : v481252 D α⁻¹ (v481252 D α y) = y := by
  rw [← w873907, nonsing_inv_mul _ (w823828 h)]
  exact (congrArg (· *ᵥ y) L.w261683).trans (one_mulVec y)
theorem w846888 (h : D.v463352 D α) (h' : D.v463352 D β) : D.v463352 D (α * β) :=
  w971319 (by rw [det_mul]; exact (w823828 h).mul (w823828 h')) (L.w954675.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [w873907]; exact w640331 h (w640331 h' m)
theorem w886663 (h : D.v463352 D α) : D.v463352 D α⁻¹ :=
  w971319 (isUnit_nonsing_inv_det _ (w823828 h)) (L.w954675.v308409 h.2.2.1 (mul_nonsing_inv _ (w823828 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.w984431 h).2 m
    exact Set.mem_of_eq_of_mem (w764554 h z) a
theorem w004546 (C : D.v410370) {δ : w473129 D.n} (d : δ ∈ D.w499190 3) {a : w295602 D.n ℚ} (h : ∀ x ∈ D.X, w776185 D x a) : w430843 δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := w234091.w404253 a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((w234091.w964141 C).one' w350410 d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show w729349 ((n : ℚ) • a) = (n : ℝ) • w729349 a from funext fun i => by simp [w729349], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := w234091.w680328 δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((w234091.v745273 n0).1 this).symm
theorem w655604 {n : ℕ} {J : w427199 n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem w757348 (cn : w731612) (wn : w234091.w023450) (sp : w234091.w792789) : w973852 := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.w750543 (w456816 C i) := fun i => (B.w499379 i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, v778588 c (Function.update (w456816 C ∘ I) p f) x =
      ((of fun i => w636601 c (w456816 C (I i)) x).updateRow p (w636601 c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => w636601 c f x) (w456816 C ∘ I) p f i)
  have w630743 : ∀ i, w636601 c (w624951.v728589 α k (w456816 C i)) x = w636601 c (w624951.v728589 β k (w456816 C i)) x := fun i => w655604 hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (w640331 a m) _ (w640331 b m)).1 ⟨D.w825404 (v083616 β) x ^ k / D.w825404 (v083616 α) x ^ k,
    div_ne_zero (pow_ne_zero _ (w542547 cn b m)) (pow_ne_zero _ (w542547 cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (w542547 cn b m))).1 (congrFun (w630743 i) 0)).symm.trans (by
        change C.θ 3 (v481252 D α x) i / _ * _ = _ / _ * C.θ 3 (v481252 D α x) i
        ring)⟩
  have w773168 : ∀ y, v481252 D (w430843 δ) y = v089970 δ y := congrFun (v286093.w555126 δ)
  obtain ⟨s, S, hs, w986635⟩ : ∃ s, D.v463352 D s ∧ β * s = w430843 δ * α ∧ v481252 D s x = x :=
    ⟨_, w846888 (w886663 b) (w846888 ((w229411 D 3).2 δ (((w229411 D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (w823828 b), by rw [w873907, w873907, w773168, ← hδ, w764554 b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := w705186 c w764984 w926741 (w425014 S) m
  obtain ⟨r, t2⟩ := t2 _ (w891053 cn S k)
  rw [show w343542 s *ᵥ x = x from w986635] at t1 t2
  have w367541 : ∀ i, w636601 c (w624951.v728589 β k (w456816 C i)) x = w636601 c (w624951.v728589 β k (w456816 C i)) x ᵥ* w683382 _ r _ := fun i =>
    (w630743 i).symm.trans ((w879997 c (fun y n => by
      have e1 := w011665 cn (α := w430843 δ) (k := k) (f := w456816 C i) a n
      rw [← hs, w011665 cn S n, w028910] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (w666471 cn (w854350 w i) d (w640331 a n)).symm) m).trans (t2 _ (w065635
        (w342029 c w764984 w926741 (w425014 b) (B.w499379 i)).1 (w006277 cn _).1 (fun y n => w542547 cn b n) k)))
  obtain ⟨J, w513829⟩ := (W _ (w640331 b m)).2
  have n0 : (of fun i => w636601 c (w624951.v728589 β k (w456816 C (J i))) x).det ≠ 0 :=
    (w147461 c w764984 w926741 cn b m fun i => ho (J i)).trans_ne (div_ne_zero w513829 (pow_ne_zero _ (w542547 cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => w367541 (J i) :
    (of fun i => w636601 c (w624951.v728589 β k (w456816 C (J i))) x) = (of fun i => w636601 c (w624951.v728589 β k (w456816 C (J i))) x) * w683382 _ r _))
  generalize 1 / D.w825404 (v083616 s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [w683382, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := v099498 c w764984 w926741 m
  have p1 : D.pm x = (w343542 s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : w343542 s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have w871141 : ∀ A B : w427199 D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [w063846.pm, w063846.w046811, L.w108612, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, w871141, w871141, w871141] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize w343542 s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, w343542 s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, w780697, w991243⟩, -⟩ := sp D
  have le : U ⊔ D.w481399 U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((w991243 x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.w954675.w059037 S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.w990276.2 fun φ => (L.w717446 φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w823828 b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((w780697 v).1 h), b' v ((w780697 v).1 h), w004546 C d ((w780697 v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end w581521.w624951.Q
